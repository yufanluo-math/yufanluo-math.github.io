"""Check distribution and recorded evidence. This script never invokes Lean."""
from pathlib import Path
from hashlib import sha256
import json
import tarfile
import csv
import io

base = Path(__file__).resolve().parent

def require(ok, info):
    if not ok:
        raise SystemExit("Check failed for " + str(info))

def digest(data):
    return sha256(data).hexdigest()

for entry in (base/'SHA256SUMS').read_text('utf-8').splitlines():
    checksum, path = entry.split('  ', 1)
    f = (base/path).resolve()
    require(f.is_relative_to(base) and digest(f.read_bytes()) == checksum, path)
print('Verified distribution checksums.')

expected = {'NumberFields.tar.xz':4818, 'FunctionFields.tar.xz':2365,
            'Paper.tar.xz':2330, 'NumberFields-Statements.tar.xz':2153}
allowed = {'propext','Classical.choice','Quot.sound'}
for archive, count in expected.items():
    with tarfile.open(base / archive, 'r:xz') as tar:
        contents = {}
        for item in tar:
            if item.isdir():
                continue
            require(item.isfile() and item.name not in contents, item.name)
            contents[item.name] = tar.extractfile(item).read()
    names = list(contents)
    require(names and len({x.split('/')[0] for x in names}) == 1, archive)
    prefix = names[0].split('/')[0] + '/'
    def read(key):
        return contents[prefix+key]
    def obj(key):
        return json.loads(read(key))
    def recorded(key, name):
        require(("'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]") in read(key).decode(), key)
    for key, h in obj('FILES.sha256.json').items():
        require(digest(read(key)) == h, key)
    manifest = obj('manifest.json')
    require(len(manifest)==count, archive)
    for module, item in manifest.items():
        require(digest(read('src/'+item['file']))==item['sha256'], module)
    require(read('lean-toolchain').strip()==b'leanprover/lean4:v4.33.1', archive)
    require(any(d['name']=='mathlib' and d['rev']=='0df444a360eaa60ab8c11dca51a86af692955474'
                for d in obj('lake-manifest.json')['packages']),archive)
    if archive=='NumberFields.tar.xz':
        recorded('Statement.log','NumberFieldLifting.theorem_1_1')
        recorded('evidence/nf-prove.log','NumberClaim.proved')
        r=obj('evidence/empty.json')
        require(r['root']=='NumberClaim.proved' and r['statement']=='NumberClaim.target'
                and set(r['axioms'])==allowed and r['status']=='PASS'
                and r['imports']==r['trust_level']==0,archive)
        require(set(r['sources'])=={'NumberClaim.lean','ProveNumber.lean','NumberEmpty.lean'},archive)
        require(set(r['logs'])=={'nf-claim.log','nf-prove.log','nf-empty.log'},archive)
        for fn,h in r['sources'].items():
            require(digest(read(fn))==h,fn)
        for fn,h in r['logs'].items():
            require(digest(read('evidence/'+fn))==h,fn)
        require('from_empty.py' in obj('FILES.sha256.json'),archive)
        total=r['all_reachable_declarations']
        require(read('evidence/nf-empty.log').decode().rstrip().endswith(
            f'PASS NumberClaim.proved from empty environment, {total} declarations, 3 axioms, 0 imports'),archive)
        for src,link in [('NumberClaim.lean','NumberClaim.txt'),('ProveNumber.lean','ProveNumber.txt'),
                         ('NumberEmpty.lean','NumberEmpty.txt'),('evidence/nf-empty.log','NFReplay.txt')]:
            require(read(src)==(base/'records'/link).read_bytes(),link)
    if archive=='FunctionFields.tar.xz':
        recorded('evidence/ProveClaim.log','LiftingClaim.proved')
        r=obj('evidence/empty.json')
        require(r['root']=='LiftingClaim.proved' and set(r['axioms'])==allowed
                and r['status']=='PASS' and r['imports']==r['trust_level']==0,archive)
        for fn,h in r['logs'].items():
            require(digest(read('evidence/'+fn))==h, fn)
    if archive in ('Paper.tar.xz','NumberFields-Statements.tar.xz'):
        require(obj('evidence/summary.json')['status']=='PASS', archive)
    if archive=='Paper.tar.xz':
        require(read('results.tsv')==(base/'results.tsv').read_bytes(),'results.tsv')
        types=obj('evidence/types.json')
        with io.StringIO(read('results.tsv').decode()) as f:
            rows=list(csv.reader(f,delimiter='\t'))[1:]
        require(len(rows)==76 and len({r[1] for r in rows})==27,'results.tsv')
        for _,num,_,_,name,path in rows:
            require(name in types and prefix+path in names, name)
    print(archive, 'verified', count, 'source modules')
print('File integrity and recorded evidence checked. No Lean proof has been rerun by this script.')
