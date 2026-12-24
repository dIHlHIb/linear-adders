"""Independent verifier. No imports from the generator, and no Boolean gates as data.
Evaluate unary actions using their two-bit truth tables. Test every legal prefix
cut on all small Boolean words. Construct relative deadlines by carrying binary
weights, exercising the full-size base case and real branching thresholds."""
from itertools import product
from functools import lru_cache
def apply(x,y,op):return max(x,y) if op else min(x,y)
def fold(v,op):
    y=v[-1]
    for i in range(len(v)-2,-1,-1):y=apply(v[i],y,(op+i)%2)
    return y
def verify():
    checks=0
    for n in range(2,13):
        for v in product((0,1),repeat=n):
            for op in (0,1):
                expected=fold(v,op)
                for k in range(1,n,2):
                    a=fold(v[:k],op)
                    z=fold(v[k:],1-op)
                    for t in v[1:k:2]:z=apply(z,t,1-op)
                    assert apply(a,z,op)==expected
                    checks+=1
    print('raw prefix checks',checks)
    checks=0
    for op in (0,1):
        for seq in product([(0,0),(0,1),(1,1)],repeat=6):
            # G = T(e). P can be a don't-care at an absorbing output.
            e=1-op
            for final in (0,1):
                target=final
                for u in reversed(seq):target=u[target]
                right=final
                for u in reversed(seq[3:]):right=u[right]
                # Three-map prefix, followed by its tail.
                a=e
                for u in reversed(seq[:3]):a=u[a]
                if op:mask=int(all(u[1] for u in seq[:3]))
                else:mask=int(any(u[0] for u in seq[:3]))
                assert apply(a,apply(mask,right,e),op)==target
                checks+=1
    print('transfer checks',checks)
def ceil(x):return (x-1).bit_length()
def grouped(m,s,t):
    # table of relative arrival weights by term, including truncation of last group
    w=4<<t
    total=s
    for start in range(0,m,16):
        z=min(m-start,16)
        ready=1<<(ceil(w)+1+ceil(z))
        if start:ready=2*max(ready,1<<ceil(start))
        total+=ready
    return ceil(total)
@lru_cache(None)
def replay(m,s,t,d):
    R=128<<t
    low=2*ceil(R)+2
    assert d>=low and (R+d-low)*m+s<=1<<d
    if d==low:
        value=grouped(m,s,t)
    else:
        half=1<<(d-1)
        fee=R+d-low-1
        if m*fee<=half and s<=half:value=1+max(ceil(s) if s else 0,replay(m,0,t,d-1))
        elif s>=half:value=1+max(d-1,replay(m,s-half,t,d-1))
        else:
            k=1+2*((half-s-fee)//(2*fee))
            assert 0<k<m
            value=1+max(replay(k,s,t,d-1),replay(m-k,k,t,d-1))
    assert value<=d
    return value
if __name__=="__main__":
    verify()
    for t in range(2,7):
        R=128<<t
        counts=0
        for m in [1,2,15,16,17,31,32,33,4*R-1,4*R]:
            for s in [0,1,4*R*R-m*R]:
                if s>0 and m==4*R:continue
                assert grouped(m,s,t)<=ceil(m*R+s)
                counts+=1
        for p in range(2,10):
            for diff in [-1,0,1]:
                m=R*(1<<p)+diff
                replay(m,0,t,ceil(2*m*R))
                counts+=1
        print("R cases cached",R,counts,replay.cache_info().currsize)
