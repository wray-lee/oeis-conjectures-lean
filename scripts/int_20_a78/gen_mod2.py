# Generate the kernel-checked chunk lemmas of Proofs/INT_20_A78/Mod2.lean.
# st n = (w_{n+2}, w_{n+1}, w_n, u_{n+2}, u_{n+1}, u_n), w = P mod (2,Phi9), u = P' mod (2,Phi9).
# Usage: python gen_mod2.py > chunk.lean  (prints the generated block only)
import io, contextlib, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from explore2 import run_mod2

K = 8
TOP = 264          # last chunk start; chunks cover indices < TOP + K = 272
P, D = run_mod2(TOP + K + 4)

def vec(v):
    v = list(v) + [0]*(6-len(v))
    return '![' + ', '.join(str(x) for x in v[:6]) + ']'

def lit(n):
    return '⟨' + ', '.join([vec(P[n+2]), vec(P[n+1]), vec(P[n]), vec(D[n+2]), vec(D[n+1]), vec(D[n])]) + '⟩'

out = []
for n in range(K, TOP + 1, K):
    out.append(f'lemma st_{n} : st {n} = {lit(n)} := by')
    out.append(f'  rw [st_add {n-K} {K}' + (f', st_{n-K}]' if n - K > 0 else ']') + '; decide +kernel')
out.append(f'lemma st_268 : st 268 = st 16 := by')
out.append(f'  rw [st_add 264 4, st_264, st_16]; decide +kernel')
out.append('')
for n in range(0, TOP + 1, K):
    out.append(f'lemma ag_{n} : allGood {n} (st {n}) {K} = true := by')
    out.append(f'  rw [' + (f'st_{n}' if n else 'show st 0 = st0 from rfl') + ']; decide +kernel')
out.append('')
names = ', '.join(f'ag_{n}' for n in range(0, TOP + 1, K))
out.append(f'''lemma good_lt (n : ℕ) (h : n < {TOP + K}) : good n (st n) = true := by
  have key : ∀ q < {TOP // K + 1}, allGood ({K} * q) (st ({K} * q)) {K} = true := by
    intro q hq
    interval_cases q
    exacts [{names}]
  have := allGood_spec ({K} * (n / {K})) {K} (key (n / {K}) (by omega)) (n % {K}) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this''')
print('\n'.join(out))
