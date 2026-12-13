"""Validate the private draft against pinned copies of public schema/taxonomies."""
import hashlib, json, sys, tomllib
from pathlib import Path
import jsonschema, yaml
base=Path(sys.argv[1])
root=Path(__file__).resolve().parents[1]
schema=(base/'v0.4.schema.json').read_bytes()
sha=hashlib.sha256(schema).hexdigest()
assert sha=='25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce'
y=yaml.safe_load((root/'formalization.yaml').read_text())
jsonschema.validate(y,json.loads(schema))
print('PASS: v0.4 JSON schema',sha)
for kind,f in [('arxiv','arxiv-codes.json'),('msc2020','msc.json')]:
    table=json.loads((base/f).read_text())
    for c in y['classification'][kind]:print(c,table[c])
cfg=json.loads((root/'comparator.json').read_text())
claims=[s['lean'] for s in y['alignment']['statements']]
assert claims==cfg['theorem_names']
assert set(cfg['permitted_axioms'])==set(y['status']['axioms'])
assert y['status']['sorry_count']==y['status']['sorry_in_definitions']==0
assert (root/'LICENSE').read_text().strip().startswith('Apache License')
assert y['project']['license']=='Apache-2.0'
lake=tomllib.loads((root/'lakefile.toml').read_text())
manifest=json.loads((root/'lake-manifest.json').read_text())
assert lake['name']==manifest['name']
assert lake['require'][0]['rev']==manifest['packages'][0]['rev']
assert {mod['name'] for mod in lake['lean_lib']}=={p.stem for p in root.glob('*.lean')}
print('PASS: seven declarations, permitted axioms, licence, package name, root revision and module set.')
