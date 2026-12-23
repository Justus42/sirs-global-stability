"""Lean data and kernel check of the variational defect for columns l in [L0,L1) (both kinds). usage: gen_variation.py out.lean L0 L1 substep [bad]"""
import pickle,sys
out=pickle.load(open('cert4.pkl','rb')); SS=int(sys.argv[4]); c=out[SS]; n=200; L0,L1=int(sys.argv[2]),int(sys.argv[3]); TOL=3e-8; pv=38; W=48; b=1<<47
Vi=c['Vi']; A2=c['A2']; G2=c['G2']; d=len(A2[0])
enc=lambda p:'0x%x'%sum((x+b)<<(W*i) for i,x in enumerate(p))
f=open(sys.argv[1],'w'); p=lambda *a:print(*a,file=f)
p('set_option maxRecDepth 100000')
js=range(L0-1,L1+40); p('/-- (al_j, g_j) -/\ndef ag : List (Nat × Nat) := ['+',\n'.join('(%s, %s)'%(enc(A2[j%n]),enc(G2[j%n])) for j in js)+']')
tot=0;mx=0
p('/-- column `l`: `(x_j, y_j)` for `j = l, l+1, …` -/\ndef colsV : List (Nat × List (Nat × Nat)) := [')
rows=[]
for l in range(L0,L1):
    for kind in (0,1):
        ll=l+n*kind; K=max([k for k in range(60) if any(Vi[(l+k)%n][ll]) or any(Vi[n+(l+k)%n][ll])])
        rows.append('(%d, [%s])'%(l-L0,', '.join('(%s, %s)'%(enc(Vi[(l+k)%n][ll]),enc(Vi[n+(l+k)%n][ll])) for k in range(K+1)))); tot+=2*(K+2)
if len(sys.argv)>5: t=rows[1]; k=t.index('0x',30)+80; rows[1]=t[:k]+('0' if t[k]!='0' else '8')+t[k+1:]
p(',\n'.join(rows)+']')
p(f'''
/-- the coefficients of `N` (digits in base `2^48`, minus `2^47`), summed with weights `B^i`, `B = 2^160` -/
def ev : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, N => N % {1<<W} + (ev k (N / {1<<W})) * {1<<160}
def ev' (i : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, N => i * (N % {1<<W}) + (ev' (i + 1) k (N / {1<<W})) * {1<<160}
def evI (N : Nat) : Int := (ev {d} N : Nat) - ({b*sum(1<<(160*i) for i in range(d))} : Nat)
def evD (N : Nat) : Int := (ev' 1 {d-1} (N / {1<<W}) : Nat) - ({b*sum((i+1)<<(160*i) for i in range(d-1))} : Nat)
def small (δU M : Nat) (E : Int) : Bool :=
  match E + (δU : Int) with
  | Int.ofNat N => Nat.beq (N &&& M) 0 && Nat.ble N {(1<<(160*(2*d-1)))-1}
  | Int.negSucc _ => false
def defX (δU M : Nat) (a gm x x' xm ym : Int) : Bool :=
  small δU M ({1<<(2*pv)} * x' + {c['mv']} * (a * x - gm * (xm + ym)))
def defY (δU M : Nat) (a g x y y' : Int) : Bool :=
  small δU M ({1<<pv} * (a * y') + {c['cv']} * (g * y + {1<<pv} * x))
def colOk (δ M : Nat) : List (Nat × Nat) → Int → Int → Int → List (Nat × Nat) → Bool
  | [], _, _, _, _ => false
  | (a, _) :: _, gm, xm, ym, [] => defX δ M (evI a) gm 0 0 xm ym
  | (a, g) :: r, gm, xm, ym, (x, y) :: t =>
    let a' := evI a; let g' := evI g; let x' := evI x; let y' := evI y
    defX δ M a' gm x' (evD x) xm ym && defY δ M a' g' x' y' (evD y) && colOk δ M r g' x' y' t
def allV (δ M : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (k, c) :: r => (match ag.drop k with | (_, g) :: q => colOk δ M q (evI g) 0 0 c | [] => false) && allV δ M r''')
q=int(TOL*2**(3*pv)).bit_length()-1; U=sum(1<<(160*i) for i in range(2*d-1))
p('def dU : Nat := 0x%x\ndef Ms : Nat := 0x%x'%(U<<(q-1),((1<<160)-(1<<q))*U))
p(f'theorem okV : allV dU Ms colsV = true := by decide +kernel\n#print axioms okV')
print('checks',tot,file=sys.stderr)
