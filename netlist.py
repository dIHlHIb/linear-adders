"""Gate generator, no common subexpression optimizer. OR=1 AND=0.
Inputs 2i,2i+1 are p_i,g_i, independent. Constants -1,-2 are simplified away.
The gate list is an intermediate graph. It may hold gates that feed no output;
delete those (all gates without a path to an output) to get a circuit whose
sinks are outputs. Every carry depends on g_0, so the result is connected.
timed() schedules by actual depths. The paper counts its gates directly."""
from heapq import heapify,heappop,heappush

def clog(x):return (x-1).bit_length()
def power(x):return 1<<clog(x)

class Net:
    def __init__(self,n,q=None,stress=False):
        self.n=n
        self.depth=[0]*(2*n)
        self.gates=[]
        self.q=q or power(max(4,clog(n)))
        self.D=2*clog(self.q)
        self.R=128*self.q
        self.d0=2*clog(self.R)+2
        self.L=self.q**2-1
        self.stress=stress
        self.pre={}
    def gate(self,op,x,y):
        if x<0:return y if x==-2+op else x
        if y<0:return x if y==-2+op else y
        self.gates.append((op,x,y))
        self.depth.append(1+max(self.depth[x],self.depth[y]))
        return len(self.depth)-1
    def tree(self,op,x):
        if not x:return -2+op
        while len(x)>1:
            x=[self.gate(op,x[j],x[j+1]) for j in range(0,len(x)-1,2)]+(x[-1:] if len(x)%2 else [])
        return x[0]
    def timed(self,op,terms):
        # actual delays after constant folding
        a=[(self.depth[x] if x>=0 else 0,x) for x in terms]
        heapify(a)
        while len(a)>1:
            _,x=heappop(a);_,y=heappop(a)
            z=self.gate(op,x,y)
            heappush(a,(self.depth[z] if z>=0 else 0,z))
        return a[0][1]
    def four(self,op,stream):
        if len(stream)==1:return stream[0]
        r=(len(stream)+3)//4
        children=[self.four(op,stream[j:j+r]) for j in range(0,len(stream),r)]
        vals=[];factors=[]
        for g,p in children:
            vals.append(self.gate(1-op,self.tree(1-op,factors),g))
            factors.append(p)
        return self.tree(op,vals),self.tree(1-op,factors)
    def summary(self,chunk,first,op,last):
        # last=True: terminal summary, last=False: nonterminal. Cached separately.
        key=(chunk,first,op,last)
        if key not in self.pre:
            terms=[]
            for j,x in enumerate(chunk):
                if last and j==len(chunk)-1:terms.append((x,-2+op))
                elif (first^(j%2))==op:terms.append((x,-1-op))
                else:terms.append((-2+op,x))
            g,p=self.four(op,terms)
            assert g<0 or self.depth[g]<=3*clog(self.q)+2
            assert p<0 or self.depth[p]<=self.D
            self.pre[key]=(g,p)
        return self.pre[key]
    def parts(self,C,op,terminal):
        first=op
        for i,c in enumerate(C):
            yield self.summary(c,first,op,terminal and i==len(C)-1)
            first^=len(c)%2
    def base(self,C,op,S):
        # groups of 16, all previous products formed from cheap chunk summaries
        pairs=list(self.parts(C,op,True)); terms=list(S); prefix=[]
        for start in range(0,len(C),16):
            local=[];factors=[]
            for g,p in pairs[start:start+16]:
                local.append(self.gate(1-op,g,self.tree(1-op,factors)))
                factors.append(p)
            group=self.tree(op,local)
            terms.append(self.gate(1-op,group,self.tree(1-op,prefix)))
            prefix.extend(factors)
        return self.timed(op,terms)
    def solve(self,C,op,S,d):
        m=len(C); s=len(S)
        if self.stress:
            if m<=2:return self.base(C,op,S)
            k=(m//2)|1
            if k>=m:k-=2
        else:
            assert d>=self.d0 and s+(self.R+d-self.d0)*m<=2**d
            if d==self.d0:return self.base(C,op,S)
            h=2**(d-1);B=self.R+d-1-self.d0
            if s>=h or m*B<=h:
                take=min(s,h)
                v=self.solve(C,op,S[take:],d-1)
                return self.gate(op,self.tree(op,S[:take]),v) if take else v
            k=(h-s)//B
            k-=int(k%2==0)
        assert 0<k<m and k%2
        left=self.solve(C[:k],op,S,d-1)
        nxt=[p for _,p in self.parts(C[:k],op,False)]
        right=self.solve(C[k:],1-op,nxt,d-1)
        return self.gate(op,left,right)
    def chain(self,C):
        m=len(C)
        if m<=4*self.R and not self.stress:ans=self.base(C,1,[])
        else:ans=self.solve(C,1,[],clog(2*m*self.R))
        assert self.stress or ans<0 or self.depth[ans]<=self.D+clog(8*m*self.R)
        return ans
    def local_prefix(self,raw):
        def compose(lower,higher):
            g,p=lower;h,q=higher
            return self.gate(1,h,self.gate(0,q,g)),self.gate(0,p,q)
        if len(raw)<=1:return raw
        z=self.local_prefix([compose(raw[i-1],raw[i]) for i in range(1,len(raw),2)])
        return [raw[0]]+[z[i//2] if i%2 else compose(z[i//2-1],raw[i]) for i in range(1,len(raw))]
    def adder(self):
        L=self.L
        count=power((self.n+L-1)//L)
        blocks=[];P=[];raw=[];local=[]
        for i in range(count):
            path=[];out=[]
            for j in range(i*L,(i+1)*L):
                x,y=(2*j,2*j+1) if j<self.n else (-1,-1)
                path.extend([x,y]);out.append((y,x))
            local.append(self.local_prefix(out))
            path=tuple(reversed(path))
            raw.append([path[:L],path[L:]])
            P.append(self.tree(0,list(path[1::2])))
        def full(i,h):
            C=[c for j in reversed(range(i,i+h)) for c in raw[j]]
            C[-1]=C[-1][:-1]
            return self.chain(C)
        def rec(i,m):
            if m==1:return [full(i,1)]
            h=m//2
            left=rec(i,h);right=rec(i+h,h)
            top=full(i,h)
            a=P[i+h:i+m];step=1
            while step<h:
                a=[v if j<step else self.gate(0,v,a[j-step]) for j,v in enumerate(a)]
                step*=2
            return left+[self.gate(1,v,self.gate(0,w,top)) for v,w in zip(right,a)]
        boundary=rec(0,count)
        out=[]
        for i in range(count):
            inc=boundary[i-1] if i else -1
            out.extend(self.gate(1,g,self.gate(0,p,inc)) for g,p in local[i])
        return out[:self.n]
