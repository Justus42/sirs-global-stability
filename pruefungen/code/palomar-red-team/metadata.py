# Own check of the documented metadata rules (PalomarPolicy, CONTRIBUTING.md, sections 2 and 3).
# Usage: python3 metadata.py <this repo> <clone of PalomarSubmission>   (only reads files)
import sys,yaml,json,re,subprocess
from pathlib import Path
R=Path(sys.argv[1]); P=Path(sys.argv[2])
class L(yaml.SafeLoader): pass
def m(l,n,deep=False):
    d={}
    for k,v in n.value:
        assert k.tag!='tag:yaml.org,2002:merge'
        k=l.construct_object(k,deep=True); assert k not in d,('dup',k); d[k]=l.construct_object(v,deep=True)
    return d
L.add_constructor('tag:yaml.org,2002:map',m)
t=(R/'lean/formalization.yaml').read_text(); d=yaml.load(t,L)
p=d['project']; print('name',len(p['name']),'<=300; desc',len(p['description']),'<=10000; bytes',len(t.encode()))
def ck(o):
    s=0; c=o.replace('-','')
    for ch in c[:15]: s=(s+int(ch))*2
    r=(12-s%11)%11; return c[15]==('X' if r==10 else str(r))
print('orcid checksum',[ck(a['orcid']) for a in p['authors']+p['responsible_maintainers']])
ax=json.dumps(json.load(open(P/'taxonomies/arxiv-categories.json'))); ms=json.dumps(json.load(open(P/'taxonomies/msc2020-codes.json')))
print('codes',[(c,'"%s"'%c in ax) for c in d['classification']['arxiv']],[(c,'"%s"'%c in ms) for c in d['classification']['msc2020']])
ty={'paper','book','web discussion','folklore','original-proof','other'}; re_={'formalizes','adapts','independently-proves','background','other'}
for s in d['sources']: assert s['title'] and s['relationship'] in re_ and s.get('type','other') in ty,s
print('relationships',sorted({s['relationship'] for s in d['sources']}),len(d['sources']))
print('incomplete author names:',[ (s['title'][:40],a) for s in d['sources'] for a in s.get('authors',[]) if ' ' not in a or re.match(r'^([A-Z]\. ?)+',a)])
refs=set(re.findall(r'[\w/.-]+/[\w.-]+\.(?:md|py|yaml|lean)',t))|set(re.findall(r'pr-\d+\.md',t))
for r in sorted(refs):
    print('ref',r, any((R/x).exists() for x in (r,'pruefungen/'+r,'lean/'+r)))
for f in ('lean/README.md','README.md','palomar/EXPLAINER.md'):
    for l in re.findall(r'\]\(([^)#]+)',(R/f).read_text()):
        if not l.startswith('http') and not (R/f).parent.joinpath(l).exists(): print('dead link',f,l)
