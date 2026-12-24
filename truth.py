"""Exact bit-parallel truth tables. Inputs are independent."""
from netlist import Net
def evaluate(net,outputs):
    width=1<<(2*net.n);mask=(1<<width)-1
    a=[(mask//((1<<(1<<j))+1))<<(1<<j) for j in range(2*net.n)]
    def val(x):return a[x] if x>=0 else (mask if x==-2 else 0)
    for op,x,y in net.gates:a.append((val(x)|val(y)) if op else (val(x)&val(y)))
    return a,[val(z) for z in outputs]
def add(n,q,stress):
    N=Net(n,q,stress)
    out=N.adder();a,x=evaluate(N,out)
    carry=0
    for i,b in enumerate(x):
        carry=a[2*i+1]|(a[2*i]&carry)
        assert carry==b,(n,q,stress,i)
    return 4**n
def paths(m,op,cat=()):
    # all compositions into odd parts and one arbitrary nonempty final part
    if not m:
        n=sum(cat);N=Net((n+1)//2,4,True)
        C=[];p=0
        for c in cat:C.append(tuple(range(p,p+c)));p+=c
        v=N.solve(C,op,[],0)
        raw,(got,)=evaluate(N,[v])
        truth=raw[n-1]
        for i in reversed(range(n-1)):
            truth=(truth|raw[i]) if op^(i&1) else (truth&raw[i])
        assert truth==got,(cat,op)
        return 1
    return sum(paths(m-j,op,cat+(j,)) for j in range(1,m+1) if j%2 or j==m)
for q,mode in [(2,False),(2,True),(4,False)]:
    print(q,mode,sum(add(i,q,mode) for i in range(1,9)))
print("paths",sum(paths(m,op) for m in range(1,12) for op in (0,1)))
