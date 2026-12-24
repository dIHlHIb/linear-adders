"""Independent arithmetic checks. No generator imports."""
from math import isqrt
def check(R):
    d0=(4*R**2).bit_length()-1
    tested=0
    for m in range(1,4*R+1):
        groupcost=32*max(16,R//32)
        assert groupcost<=R
        terms=R if m<=16 else ((m+15)//16)*8*R
        assert terms<=R*m
    for j in range(160):
        B=R+j
        h=(4*R**2)<<j
        assert h>=2*B*(B+1)
        # extreme s and the two sides of every rounding discontinuity for small rows
        if R<=1024 and j<3:
            for s in range(0,h+1,B):
                for a in (s,max(0,s-1),min(h,s+1),h-s,max(0,h-s-1),min(h,h-s+1)):
                    m=(2*h-a)//(B+1)
                    if a>=h or m*B<=h:continue
                    k=2*((h-a-B)//(2*B))+1
                    assert 1<=k<m and k*B+a<=h and k+(m-k)*B<=h
                    tested+=1
    print("R",R,"base",4*R,"split checks",tested)
for t in range(9,17):check(2**t)
# Large n represented solely by their bit lengths, with exact upper size and depth counts.
for p in range(5,1025):
    n=1<<p
    t=max(2,(p-1).bit_length());q=1<<t
    L=q*q-1; R=q*128
    r=((n+L-1)//L-1).bit_length()
    d0=2*(t+7)+2
    D=2*t
    nominal=0
    for j in range(r+1):
        m=2<<j
        d=(2*m*R).bit_length()-1
        if m>4*R:assert R+d-d0<=2*R
        nominal+=(1<<(r-j))*m*R
    assert nominal<=4096*n
    assert D+r+t+14<=p+(p-1).bit_length()+19
    assert 4*D+2<=p+(p-1).bit_length()+32 or p<128
print("binary lengths checked",1020)
