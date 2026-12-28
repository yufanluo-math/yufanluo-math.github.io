#!/usr/bin/env python3
"""Validate the LocalFields source distribution and its published records offline."""
from hashlib import sha256
from html.parser import HTMLParser
from pathlib import Path, PurePosixPath
from urllib.parse import urlsplit
import csv
import io
import json
import re
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = 'LocalFieldLifting-Lean-v1'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MAIN = 'FullManuscript.Verified.theorem_1_1'


def need(condition, message):
    if not condition:
        raise SystemExit(f'Failed check: {message}')


def digest(data):
    return sha256(data).hexdigest()


def external(name):
    f = HERE / name
    need(f.is_file() and f.resolve().is_relative_to(HERE) and not f.is_symlink(), name)
    return f.read_bytes()


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.hrefs = set()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if 'id' in a:
            need(a['id'] not in self.ids, a['id'])
            self.ids.add(a['id'])
        if tag == 'a':
            self.hrefs.add(a['href'])


def main():
    sums = {}
    for line in external('SHA256SUMS').decode().splitlines():
        h, path = line.split('  ', 1)
        need(path not in sums and digest(external(path)) == h, path)
        sums[path] = h
    page = Page()
    html = external('index.html').decode()
    page.feed(html)
    resources = set()
    for href in page.hrefs:
        url = urlsplit(href)
        if url.scheme:
            need(url.scheme == 'https', href)
        elif url.path:
            need(url.path in sums or url.path == 'SHA256SUMS', href)
            resources.add(url.path)
        else:
            need(url.fragment in page.ids, href)
    need(resources == (set(sums) - {'index.html'}) | {'SHA256SUMS'}, 'unlinked files')
    print('PASS website checksums, local links and fragment identifiers')

    content = {}
    with tarfile.open(HERE / 'LocalFields.tar.xz', 'r:xz') as archive:
        for member in archive:
            path = PurePosixPath(member.name)
            need(member.isfile() and path.parts[0] == ROOT and '..' not in path.parts, member.name)
            name = path.relative_to(ROOT).as_posix()
            need(name not in content and str(path) == member.name, name)
            content[name] = archive.extractfile(member).read()

    def data(key):
        return json.loads(content[key])

    def lines(key):
        return content[key].decode().splitlines()

    hashes = data('FILES.sha256.json')
    need(set(content) == set(hashes) | {'FILES.sha256.json'}, 'archive file list')
    for key, value in hashes.items():
        need(digest(content[key]) == value, key)
    for key in ('verify_source.py', 'from_empty.py', 'checks/build.py',
                'checks/KernelReplay.lean', 'checks/Statement.lean', 'checks/Example.lean',
                'LocalClaim.lean', 'ProveLocal.lean', 'LocalEmpty.lean'):
        need(key in hashes, key)
    need(content['lean-toolchain'].strip() == b'leanprover/lean4:v4.36.0-rc1', 'toolchain')
    pins = [d['rev'] for d in data('lake-manifest.json')['packages'] if d['name'] == 'mathlib']
    need(pins == ['5b040b83e23fa9897cf3e3be7ba34775eda1093d'], 'Mathlib revision')
    src = data('checks/sources.json')
    rec = data('evidence/results.json')
    need(len(src) == len(rec) == 712, 'source and build counts')
    need({row['command'][-1] for row in rec.values()} == set(src), 'module list')
    for name, row in rec.items():
        file = row['command'][-1]
        need(row['command'][:3] == ['lean', '--trust=0', '-o'] and row['code'] == 0, name)
        need(hashes[file] == row['source'] == src[file]['sha256'], file)
        need(hashes['evidence/logs/' + name + '.log'] == row['log'], name)
        for dep, inputs in row['inputs'].items():
            need(inputs == {key: rec[dep][key] for key in ('object', 'siblings')}, dep)
    need(content['evidence/FinalAudit.log'] == content['evidence/logs/FinalAudit.log'], 'audit log')
    print('PASS 712 project modules, source and dependency hashes, build records and logs')

    result = data('evidence/empty.json')
    need(result['root'] == 'LocalClaim.proved' and result['statement'] == 'LocalClaim.target'
         and result['theorem'] == MAIN and result['status'] == 'PASS'
         and result['all_reachable_declarations'] == 99334 and result['mathlib'] == pins[0]
         and result['imports'] == result['trust_level'] == 0 and set(result['axioms']) == AXIOMS,
         'independent replay record')
    need(result['verified_main_object'] == rec['VerifiedMain']['object'] and
         result['verified_main_source'] == hashes['VerifiedMain.lean'] and
         result['source_inventory'] == hashes['checks/sources.json'], 'replayed project')
    need(set(result['sources']) == {'LocalClaim.lean', 'ProveLocal.lean', 'LocalEmpty.lean'},
         'independent scripts')
    need(set(result['logs']) == {'local-claim.log', 'local-prove.log', 'local-empty.log'},
         'independent log inventory')
    for key, h in result['sources'].items():
        need(hashes[key] == h, key)
    for key, h in result['logs'].items():
        need(hashes['evidence/' + key] == h, key)
    replay = lines('evidence/local-empty.log')
    audit = lines('evidence/kernel.log')
    need(replay[-1] == 'PASS LocalClaim.proved from empty environment, 99334 declarations, 3 axioms, 0 imports',
         'main theorem replay')
    need('FOUND ' + MAIN in replay and 'FOUND LocalLift.Schmid.schmidExistence' in replay and
         'FOUND FullManuscript.Verified.localFieldClassification' in replay, 'dependency check')
    need(sum(s.startswith('KERNEL PASS ') for s in audit) == 7 and
         any(s.startswith('closure 99335,') for s in audit) and
         audit[-1] == 'PASS rooted replay from an empty kernel environment', 'seven-goal audit')
    for ax in AXIOMS:
        need('INIT MATCH ' + ax in replay and 'INIT MATCH ' + ax in audit, ax)
    for name in [MAIN, 'LocalClaim.proved']:
        line = next(s for s in lines('evidence/local-prove.log') if s.startswith("'" + name + "' depends on axioms: "))
        need(set(line.split('[', 1)[1].strip(']').split(', ')) == AXIOMS, name)
    print('PASS recorded kernel replays and axiom reports')

    aliases = {'LocalAudit.txt': 'evidence/FinalAudit.log', 'AuditReplay.txt': 'evidence/kernel.log',
               'LocalAxioms.txt': 'evidence/local-prove.log', 'LocalReplay.txt': 'evidence/local-empty.log',
               'empty.json': 'evidence/empty.json', 'Statement.txt': 'checks/Statement.lean',
               'README.txt': 'README.md', 'LocalType.txt': 'evidence/local-claim.log',
               'KernelReplay.txt': 'checks/KernelReplay.lean'}
    for f in sums:
        if f.startswith('records/'):
            k = f.split('/', 1)[1]
            need(external(f) == content[aliases.get(k, k.removesuffix('.txt') + '.lean')], f)
    need(content['results.tsv'] == external('results.tsv'), 'results.tsv')
    rows = list(csv.DictReader(io.StringIO(content['results.tsv'].decode()), delimiter='\t'))
    need(len(rows) == len({r['Lean declaration'] for r in rows}) == 11, 'index length')
    for r in rows:
        name = r['Lean declaration']
        line = lines(r['Source file'])[int(r['Line']) - 1]
        need(re.search(r'\b(?:theorem|def) ' + re.escape(name.split('.')[-1]) + r'\b', line)
             and f'<summary><code>{name}</code></summary>' in html, name)
    print('PASS published records and all 11 index entries')
    print('This check validates files and recorded evidence. Recompile with verify_source.py and from_empty.py to check the proof.')


if __name__ == '__main__':
    main()
