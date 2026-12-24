"""Upper bound for dim H(k,n,mask): k! - rank mod p of differences of sampled orbit sums.
usage: dims.py k n workers mask[,mask...] [first batch size]   (mask bit i: letters i,i+1 adjacent)"""
import sys,subprocess,threading,os,math,time
from concurrent.futures import ThreadPoolExecutor
import numpy as np, psutil
psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
HERE=os.path.dirname(os.path.abspath(__file__)); EXE=os.path.join(HERE,'mk_orb.exe'); P=2**31-1
def rank(A):
    A=np.array(A,dtype=np.int64)%P; r=0
    for c in range(A.shape[1]):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; A[[r,i]]=A[[i,r]]; A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        for j in range(r+1,A.shape[0]):          # products < 2^62
            f=A[j,c]
            if f: A[j,c:]=(A[j,c:]-f*A[r,c:])%P
        r+=1
        if r==A.shape[0]: break
    return r
def rows(k,n,m,cnt,start,W):
    step=max(1,min(8,cnt//W)); jobs=[(s,min(step,start+cnt-s)) for s in range(start,start+cnt,step)]
    def run(j):
        o=subprocess.run([EXE,str(n),str(k),str(m),str(j[1]),'249',str(j[0])],capture_output=True,text=True,check=True).stdout
        return [list(map(int,l.split())) for l in o.splitlines()]
    with ThreadPoolExecutor(W) as ex: return [r for b in ex.map(run,jobs) for r in b]
def dim(k,n,m,W):
    F=math.factorial(k); R=[]; last=None
    while True:                                   # stop when 40 more orbits add no rank
        want=40 if R else FIRST or min(F+10,200)
        R+=rows(k,n,m,want if len(R)<F else 40,len(R),W); A=np.array(R,dtype=np.int64); d=rank(A[1:]-A[0])
        if d==last: return F-d,len(R)
        last=d
k,n,W=map(int,sys.argv[1:4]); FIRST=int(sys.argv[5]) if len(sys.argv)>5 else 0
for m in map(int,sys.argv[4].split(',')):
    t=time.time(); d,no=dim(k,n,m,W)
    print(k,n,''.join(str(m>>i&1) for i in range(k-1)),'dim<=',d,'orbits',no,'%.0fs'%(time.time()-t),flush=True)
