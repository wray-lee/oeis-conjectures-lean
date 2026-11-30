Lc=lambda d,t:(t//d)*d+((t//d+t%d)%d)
Rc=lambda d,t:((t//d+t%d)%d)*d+(t%d)
c45=[-4,4,1,-3,3]; c6911=[-8,8,2,-4,3,-3,3]
out=[]
for d,K,c in [(4,5,c45),(5,5,c45),(6,7,c6911),(9,7,c6911),(11,7,c6911)]:
    N=d*d
    P=[[1 if t//d==0 else 0 for t in range(N)]]
    for k in range(K): P.append([P[-1][Lc(d,t)]+P[-1][Rc(d,t)] for t in range(N)])
    assert all(P[K][t]==sum(c[j]*P[j][t] for j in range(K)) for t in range(N)), d
    for k in range(K+1):
        rows=['['+', '.join(map(str,P[k][i*d:(i+1)*d]))+']' for i in range(d)]
        out.append(f"def P{d}_{k} : List (List Int) :=\n  ["+",\n   ".join(rows)+"]")
    print("checked",d)
open('data_companion.lean','w').write('\n'.join(out)+'\n')
print('ok')
