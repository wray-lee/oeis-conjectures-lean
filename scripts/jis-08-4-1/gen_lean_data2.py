c=[-64,96,-32,-16,28,-30,32,-27,22,-15,10,-7,4]
Lc=lambda d,t:(t//d)*d+((t//d+t%d)%d)
Rc=lambda d,t:((t//d+t%d)%d)*d+(t%d)
out=[]
for d in (22,27):
    N=d*d
    P=[[1 if t//d==0 else 0 for t in range(N)]]
    for k in range(13): P.append([P[-1][Lc(d,t)]+P[-1][Rc(d,t)] for t in range(N)])
    assert all(P[13][t]==sum(c[j]*P[j][t] for j in range(13)) for t in range(N))
    for k in range(14):
        rows=['['+', '.join(map(str,P[k][i*d:(i+1)*d]))+']' for i in range(d)]
        out.append("def P%d_%d : List (List Int) :=\n  [" % (d,k) + ",\n   ".join(rows) + "]")
open('data2.lean','w').write('\n'.join(out)+'\n')
print('ok')
