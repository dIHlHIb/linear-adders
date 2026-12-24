"""Independent per-output verifier for arbitrary monotone AND/OR gate lists."""
from netlist import Net
def verify(n,nodes,wires):
    depths=[0]*(n*2)
    for op,l,r in nodes:
        assert op in (0,1) and 0<=l<len(depths) and 0<=r<len(depths)
        depths.append(1+max(depths[l],depths[r]))
    for i,result in enumerate(wires):
        # Lane j tests the minterm generated at g_j. Lane n+j is a maximal zero
        # assignment stopped by p_j (j=0 by no remaining generators).
        allbits=(1<<n)-1
        out=[]
        for t in range(n):
            if t>i:
                out.extend([allbits<<n,allbits<<n])
                continue
            out.append((1<<t)-1 | ((allbits ^ ((1<<t) if t else 0)) << n))
            out.append(1<<t | ((allbits ^ ((1<<(t+1))-1)) << n))
        for op,l,r in nodes:
            out.append((out[l]|out[r]) if op==1 else (out[l]&out[r]))
        mask=(1<<(i+1))-1
        assert out[result]&mask==mask and (out[result]>>n)&mask==0,i
    return max(depths)
for n,q,force in [(31,2,True),(64,2,False),(101,2,True),(128,None,False),(193,4,False)]:
    tree=Net(n,q,force)
    wires=tree.adder()
    print("n q force gates depth boundaries",n,tree.q,force,len(tree.gates),verify(n,tree.gates,wires),n*(n+1))
# Exercise the actual integer splitting rule outside small bases on short artificial chunks.
# R is changed here only to make recursion easy to hit. D is deliberately generous.
for m in (41,89,151,303):
    t=Net((m+1)//2,4)
    t.R=4;t.d0=6;t.D=10
    # every odd chunk is one literal, read high to low starting at g
    c=[(j,) for j in range(m,0,-1)]
    v=t.chain(c)
    # check all minimal ones and maximal zeros for the single last carry
    n=(m+1)//2
    outputs=[]
    for i in range(n-1):
        if not i:outputs.append(1)
        else:outputs.append(t.gate(1,2*i+1,t.gate(0,2*i,outputs[-1])))
    d=verify(n,t.gates,outputs+[v])
    print("split path",m,t.depth[v],2*n)
