# Usage: python3 -I compare_source_checks.py OLD NEW, two versions of lean/scripts/source_check.py.
# Same small projects with one fault each; reports faults that OLD rejects and NEW accepts.
import subprocess,shutil,pathlib,sys,tempfile
OLD,NEW=map(pathlib.Path,sys.argv[1:3]); W=pathlib.Path(tempfile.mkdtemp())/'w'; shutil.rmtree(W,ignore_errors=True); W.mkdir()
O='@[expose] public section'
def small(d,sairs=False):
    shutil.rmtree(d,ignore_errors=True); (d/'SIRS').mkdir(parents=True)
    f={'SIRS.lean':'module\n\npublic import SIRS.Model\n',
     'SIRS/Model.lean':f'module\n\npublic import Mathlib\n\n/-! Text. -/\n\n{O}\n\ndef SIRS.two : Nat := 2\n'}
    def pair(s,ns):
        st=f'theorem {ns}.main : 1 + 1 = 2 := by'
        f[f'Challenge{s}.lean']=f'module\n\npublic import Mathlib\n\n{O}\n\n{st}\n  sorry\n'
        f[f'Solution{s}.lean']=f'module\n\npublic import SIRS.Model\n\n{O}\n\n{st}\n  rfl\n'
        f['comparator'+('-sairs' if s else '')+'.json']='{"challenge_module": "Challenge%s", "solution_module": "Solution%s", "theorem_names": ["%s.main"], "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}'%(s,s,ns)
    pair('','SIRS')
    if sairs: pair('SAIRS','SAIRS')
    return f
def run(script,f):
    d=W/'t'; shutil.rmtree(d,ignore_errors=True)
    for k,v in f.items():
        p=d/k; p.parent.mkdir(parents=True,exist_ok=True); p.write_text(v)
    r=subprocess.run([sys.executable,'-I',str({'old':OLD,'new':NEW}[script]),str(d)],capture_output=True,text=True)
    return r.returncode,(r.stdout+r.stderr)
lines=['axiom bad : False','theorem g : False := by\n  sorry','def g : Nat := sorry','run_cmd pure ()','#eval 1','import Lake','public import Lake','open Lean','set_option debug.skipKernelTC true','macro "x" : term => `(1)','@[simp] theorem q : True := trivial','theorem q : True := by native_decide','unsafe def u := 1','-- import','notation "x" => 1','elab "x" : term => 1','instance : Inhabited Nat := ⟨0⟩','initialize pure ()','theorem h : 1=1 := by\n  sorry\n','public def z := 1','@[implemented_by x] def y := 1','@[extern "c"] def y : Nat := 1']
muts=[]
for t in ['SIRS/Model.lean','Challenge.lean','Solution.lean','SIRS.lean']:
    for l in lines: muts.append((t,'end',l))
    for l in ['public import Challenge','public import Solution','public import Lean','import Mathlib','public import SIRS.Model','public import Mathlib.Data.Nat.Basic','public import Controls.X']: muts.append((t,'imp',l))
for n in ['Extra.lean','lakefile.lean','Mathlib/Fake.lean','SIRS/a-b.lean','controls/Controls/Z.lean','challenge.lean']: muts.append((n,'new','theorem t : True := trivial'))
for a,b in [('"propext"','"sorryAx"'),('"SIRS.main"',''),('"Solution"','"SIRS"'),('"definition_names": []','"definition_names": ["a"]'),('{','{"x":1,')]: muts.append(('comparator.json',a,b))
for n in ['Challenge.lean','Solution.lean','comparator.json','SIRS.lean']: muts.append((n,'del',''))
def apply(f,m):
    t,k,l=m; f=dict(f)
    if k=='end': f[t]=f[t]+l+'\n'
    elif k=='imp': f[t]=f[t].replace('public import',l+'\npublic import',1)
    elif k=='new': f[t]=l
    elif k=='del': f.pop(t)
    else: f[t]=f[t].replace(k,l,1)
    return f
b=small(W/'x'); s=small(W/'x',True); diff=0; rej=0
print('base old/new/new+sairs',run('old',b)[0],run('new',b)[0],run('new',s)[0])
for m in muts:
    o,n,ns=run('old',apply(b,m)),run('new',apply(b,m)),run('new',apply(s,m))
    rej+=o[0]!=0
    if (o[0]==0)!=(n[0]==0) or (o[0]!=0 and ns[0]==0): diff+=1; print('DIFF',m,o,n,ns)
print(len(muts),'mutations; rejected by old:',rej,'; new weaker/different:',diff)
# same mutations on second entry must have same verdict as on first
d2=0
for m in muts:
    if m[0] in('Challenge.lean','Solution.lean','comparator.json') or m[0]=='challenge.lean':
        m2=(m[0].replace('Challenge.','ChallengeSAIRS.').replace('Solution.','SolutionSAIRS.').replace('comparator.','comparator-sairs.'),m[1].replace('"Solution"','"SolutionSAIRS"').replace('SIRS.main','SAIRS.main') if m[0]=='comparator.json' else m[1],m[2])
        a,bb=run('new',apply(s,m))[0],run('new',apply(s,m2))[0]
        if (a==0)!=(bb==0): d2+=1; print('ASYM',m,a,m2,bb,run('new',apply(s,m2))[1][:200])
print('asymmetry between entries:',d2)
f=dict(s); [f.pop(k) for k in ['ChallengeSAIRS.lean','SolutionSAIRS.lean','comparator-sairs.json']]; print('second entry removed entirely:',run('new',f))
for t,l in [('Solution.lean','public import SolutionSAIRS'),('Solution.lean','public import ChallengeSAIRS'),('Challenge.lean','public import ChallengeSAIRS'),('ChallengeSAIRS.lean','public import Challenge')]: print(t,l,run('new',apply(s,(t,'imp',l)))[0])
