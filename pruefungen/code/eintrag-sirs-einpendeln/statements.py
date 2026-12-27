"""List the definitions of ChallengeWaningSIRS.lean and of the reviewed Statement files, without comments.

Usage: python3 statements.py LEAN_FOLDER. SAME: equal text. The others are printed for comparison by eye.
"""
import re,sys,subprocess
R=sys.argv[1].rstrip('/')+'/'
def rd(p): return open(R+p).read()
def strip(s):
    s=re.sub(r'/-.*?-/','',s,flags=re.S); s=re.sub(r'--.*','',s); return re.sub(r'\s+',' ',s)
ch=strip(rd('ChallengeWaningSIRS.lean')); so=strip(rd('SolutionWaningSIRS.lean'))
def decls(s):
    parts=re.split(r'(?=(?:noncomputable )?\b(?:def|structure|theorem|lemma)\s)',s)
    d={}
    for p in parts:
        m=re.match(r'(?:noncomputable )?(def|structure|theorem|lemma)\s+(\S+)\s*(.*)',p)
        if m: d.setdefault(m.group(2),[]).append(p.strip())
    return d
C=decls(ch)
for sub in ['InfectionAge','InfectionNetwork','InfectionResponse','FixedProtection','ProtectionSpread','GammaProtection']:
    S=decls(strip(rd(f'SIRS/{sub}/Statement.lean')))
    print('##',sub)
    for n,v in S.items():
        same=n in C and any(re.sub(r' (namespace|end|variable|/-).*','',a)==re.sub(r' (namespace|end|variable).*','',b) for a in v for b in C[n])
        print('  ',n,'SAME' if same else ('in Challenge, differs' if n in C else 'not in Challenge'))
print('=================')
want={'InfectionNetwork':['Net','link','IsCourse','ExactlyOneCourse','EndemicLevel','Settling'],'InfectionResponse':['Net','Valid','nextGen','IsCourse','IsEndemic','ExactlyOneCourse','EndemicLevel','Settling','single','OnePopulation','ExampleResponses'],'InfectionAge':['ExactlyOneCourse','EndemicLevel','Settling'],
'FixedProtection':['IsCourse','IsWave','WavesExist','WaveInNumbers','OnlyTheDistributionMatters','UniqueCourse','startOf','OrdinaryCase'],'ProtectionSpread':['stillProtected','IsWave','HasWave','LittleVariationGivesWaves','GammaWaves'],'GammaProtection':['R0','Infected','ExactlyOneCourse','Settling']}
for sub,ns in want.items():
    S=decls(strip(rd(f'SIRS/{sub}/Statement.lean')))
    for n in ns:
        print('##',sub,n)
        for v in S.get(n,['MISSING']): print('   ',v)
