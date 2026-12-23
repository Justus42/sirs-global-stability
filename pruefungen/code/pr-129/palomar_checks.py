import sys; sys.path.insert(0,sys.argv[1])
from pathlib import Path
from scripts.source_requirements import inspect_lean_sources
from scripts import submission_contract as c
from scripts.verification_errors import *
R=Path(sys.argv[2])
rep,iss=inspect_lean_sources(R); print(rep,[str(i) for i in iss])
try:
    d=c.load_formalization_metadata(R/'lean/formalization.yaml'); print('metadata OK'); p=c.normalized_provenance(d); print({k:(v if not isinstance(v,(list,dict)) else len(v)) for k,v in p.items()})
except Exception as e: print('META FAIL',type(e),e, getattr(e,'issues',None))
import json; d=d
yd=' '.join(d['project']['description'].split())
ab=open('/mnt/project-files/palomar-eintrag1/TITEL-UND-ABSTRACT.md').read()
t,b=ab.split('\n',1); print('title same',t[2:]==d['project']['name'],'abstract same',' '.join(b.split())==yd, len(yd.split()),'words')
