"""Generate Proofs/A262999/*.lean: kernel certificate that a(7872413) = 1.

Usage: python gen.py [--dev]   (--dev: chunk data only, goodAll is sorry; for iterating on Main)
Sieve infrastructure (lines 76-402 of Patel's A262995Refutation.lean, MIT) is copied verbatim.
"""
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).parent
OUT = HERE.parent.parent / "Proofs" / "A262999.lean"
N, K0, M0 = 7872413, 15015, 4749
GAP, WIN, MAXPTS = 4096, 524288, 300

X = 140_000_000
s = np.ones(X + 1, dtype=np.bool_)
s[:2] = False
for p in range(2, int(X**0.5) + 1):
    if s[p]:
        s[p * p :: p] = False
cnt_below = np.zeros(X + 2, dtype=np.int32)  # cnt_below[x] = #primes < x
np.cumsum(s, dtype=np.int32, out=cnt_below[1:])
del s


def pi(x):  # primes <= x
    return int(cnt_below[x + 1])


K = 1
while pi(K * (K + 1) // 2) <= N:
    K += 1
M = 1
while pi(M * M) <= N:
    M += 1
assert K * (K + 1) // 2 + 1 < X and M * M + 1 < X
vA = [pi(k * (k + 1) // 2) for k in range(K + 1)]
vB = [pi(m * m) for m in range(M + 1)]
sols = [(k, m) for m in range(1, M) for k in range(1, K) if vA[k] + vB[m] == N]
assert sols == [(K0, M0)], sols

# points: T_k + 1, m^2 + 1, fillers so consecutive gaps <= GAP
need = sorted({k * (k + 1) // 2 + 1 for k in range(K + 1)} | {m * m + 1 for m in range(M + 1)})
pts = [need[0]]
for y in need[1:]:
    while y - pts[-1] > GAP:
        pts.append(pts[-1] + GAP)
    pts.append(y)
assert pts[0] == 1
TOP = pts[-1]
D = int(TOP**0.5) + 1
while D * D <= TOP:
    D += 1
SMALL = int(D**0.5) + 1  # sieve [0, D) by 2 .. SMALL

# chunks: consecutive points, window [lo, lo + S) with lo = previous chunk's last point
chunks, i = [], 0
while i < len(pts) - 1:
    lo, j = pts[i], i + 1
    while j + 1 < len(pts) and pts[j + 1] - lo <= WIN and j - i < MAXPTS:
        j += 1
    chunks.append((lo, pts[j] - lo, pts[i + 1 : j + 1]))
    i = j
chunks[0] = (1, chunks[0][1], [1] + chunks[0][2])  # the start point (1, 0) itself, for k = 0 and m = 0

# per chunk: the k with T_k + 1 in it and the m with m^2 + 1 in it (contiguous ranges)
posA = {k * (k + 1) // 2 + 1: k for k in range(K + 1)}
posB = {m * m + 1: m for m in range(M + 1)}
splitA, splitB = [], []  # (first index, values)
ka = mb = 0
for lo, S, cp in chunks:
    ks = [posA[y] for y in cp if y in posA]
    ms = [posB[y] for y in cp if y in posB]
    assert ks == list(range(ka, ka + len(ks))) and ms == list(range(mb, mb + len(ms)))
    splitA.append((ka, [vA[k] for k in ks]))
    splitB.append((mb, [vB[m] for m in ms]))
    ka += len(ks)
    mb += len(ms)
assert ka == K + 1 and mb == M + 1


def lst(xs, per=8):
    rows = [", ".join(xs[r : r + per]) for r in range(0, len(xs), per)]
    return "[\n    " + ",\n    ".join(rows) + "]"


infra = (HERE / "infra_patel.lean").read_text(encoding="utf-8")
src = [f'''/-
# OEIS A262999: `a(7872413) = 1`, refuting the uniqueness clause of Sun's conjecture

Source (https://oeis.org/A262999, Zhi-Wei Sun, Oct 07 2015, revision #18):
"Number of ordered pairs (k, m) with k > 0 and m > 0 such that n = pi(k*(k+1)/2) + pi(m^2),
where pi(x) denotes the number of primes not exceeding x."
"Conjecture: a(n) > 0 for all n > 1, and a(n) = 1 only for n = 3, 5, 7, 35, 37, 217, 7439, 10381."

The entry's own example line also gives `a(590) = 1`, so the printed list omits 590.
This module proves `a(7872413) = 1`, which refutes the clause both as printed and with 590 added.

Method: prime counts at all points `T_k + 1` (`k ≤ {K}`) and `m^2 + 1` (`m ≤ {M}`) are certified
by a windowed bitmask sieve checked with `decide +kernel` ({len(chunks)} windows of at most {WIN} bits).
The sieve, popcount and their soundness lemmas are copied from Neal Patel's
`A262995Refutation.lean` (https://github.com/thatnealpatel/proofs, MIT licence).
No `native_decide`, no axioms beyond the standard three.
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.longLine false
set_option linter.style.header false
set_option autoImplicit false
set_option Elab.async false

namespace A262999

/-! ## Definitions -/

/-- Pairs `(k, m)`, `k, m > 0`, with `n = π(k(k+1)/2) + π(m^2)`. -/
def pairSet (n : ℕ) : Set (ℕ × ℕ) :=
  {{p | 0 < p.1 ∧ 0 < p.2 ∧
    n = Nat.primeCounting (p.1 * (p.1 + 1) / 2) + Nat.primeCounting (p.2 ^ 2)}}

/-- OEIS A262999. -/
noncomputable def a (n : ℕ) : ℕ := (pairSet n).ncard

/-- Sun's conjecture as printed on the OEIS page. -/
def Conjecture : Prop :=
  (∀ n, 1 < n → 0 < a n) ∧
    ∀ n, a n = 1 → n ∈ ({{3, 5, 7, 35, 37, 217, 7439, 10381}} : Finset ℕ)

/-- The same conjecture with the typo fixed: `590` added to the list. -/
def ConjectureWith590 : Prop :=
  (∀ n, 1 < n → 0 < a n) ∧
    ∀ n, a n = 1 → n ∈ ({{3, 5, 7, 35, 37, 217, 590, 7439, 10381}} : Finset ℕ)

''', infra, '''
/-! ## Certified point lists -/

/-- Every listed pair `(x, v)` has exactly `v` primes below `x`. -/
def GoodL (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, Nat.count Nat.Prime p.1 = p.2

theorem GoodL.append {l₁ l₂ : List (ℕ × ℕ)} (h₁ : GoodL l₁) (h₂ : GoodL l₂) : GoodL (l₁ ++ l₂) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h₁ p hp
  · exact h₂ p hp

/-- Walk the points of `l` from `x` (`c` primes below `x`) through the window bitmask `B`. -/
def chkL (B lo S : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | x, c, (y, v) :: l =>
      (lo ≤ x && x ≤ y && y - x ≤ 4096 && y ≤ lo + S &&
        v == c + segCount B (x - lo) (y - x)) && chkL B lo S y v l

theorem chkL_sound (B lo S : ℕ) (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime)
    (l : List (ℕ × ℕ)) :
    ∀ x c : ℕ, chkL B lo S x c l = true → Nat.count Nat.Prime x = c → GoodL l := by
  induction l with
  | nil => intro _ _ _ _ p hp; simp at hp
  | cons yv l ih =>
    obtain ⟨y, v⟩ := yv
    intro x c hchk hc
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime y = v := by
      have hsplit : y = x + (y - x) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (x - lo + i) = x + i by omega]
    have hgood := ih y v hrest hcount
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hcount
    · exact hgood p hp

/-! ## The sieving primes -/

''', f'''/-- The prime bitmask of `[0, {D})`, sieved by `2, …, {SMALL}`. -/
def smallSieve : ℕ := sieveW 0 {D} (List.range' 2 {SMALL - 1})

/-- The primes below `{D}`. -/
def ds : List ℕ := (List.range {D}).filter (fun p => smallSieve.testBit p)

theorem testBit_smallSieve {{i : ℕ}} (hi : i < {D}) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 {SMALL - 1}, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < {D} → p ∈ List.range' 2 {SMALL - 1} := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 {SMALL - 1}, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < {D}) _ hall h2, zero_add]

theorem mem_ds {{p : ℕ}} : p ∈ ds ↔ p < {D} ∧ p.Prime := by
  rw [ds, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `{D}^2`. -/
def NMax : ℕ := {D} * {D}

theorem testBit_sieveW_ds {{lo S : ℕ}} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]



''']

# Output: Proofs/A262999/Basic.lean, C0..C{NF-1}.lean (chunk data + kernel checks), Main.lean.
# --dev: chunk sieve checks are skipped and good{i} is `sorry`, to iterate on Main quickly.
dev = "--dev" in sys.argv
NF = 6
DIR = OUT.parent / "A262999"
DIR.mkdir(exist_ok=True)
HDR = "set_option linter.style.longLine false\nset_option autoImplicit false\nset_option Elab.async false\n\nnamespace A262999\n\n"
src.append('''/-! ## Indexed point lists -/

/-- The point whose prime count is `π(k(k+1)/2)`. -/
def fA (k : ℕ) : ℕ := k * (k + 1) / 2 + 1

/-- The point whose prime count is `π(m^2)`. -/
def fB (m : ℕ) : ℕ := m ^ 2 + 1

/-- `(f (a + i), s[i])` for `i < s.length`. -/
def ptsOf (f : ℕ → ℕ) (a : ℕ) (s : List ℕ) : List (ℕ × ℕ) :=
  List.zipWith (fun k v => (f k, v)) (List.range' a s.length) s

theorem ptsOf_append (f : ℕ → ℕ) (a : ℕ) (s t : List ℕ) :
    ptsOf f a (s ++ t) = ptsOf f a s ++ ptsOf f (a + s.length) t := by
  unfold ptsOf
  rw [List.length_append, ← List.range'_append_1, List.zipWith_append (by simp)]

theorem mem_ptsOf (f : ℕ → ℕ) (s : List ℕ) {k : ℕ} (hk : k < s.length) :
    (f k, s.getD k 0) ∈ ptsOf f 0 s := by
  rw [List.mem_iff_getElem]
  refine ⟨k, by simp [ptsOf, hk], ?_⟩
  simp [ptsOf, List.getElem_zipWith, List.getElem_range', List.getElem?_eq_getElem hk]

theorem GoodL.of_sub {l l' : List (ℕ × ℕ)} (h : GoodL l') (hs : l.isSublist l' = true) :
    GoodL l :=
  fun p hp => h p ((List.isSublist_iff_sublist.1 hs).subset hp)

''')
(DIR / "Basic.lean").write_text("".join(src) + "end A262999\n", encoding="utf-8")
nch = len(chunks)
per_file = (nch + NF - 1) // NF
for f in range(NF):
    part = ["import Proofs.A262999.Basic\n\n" + HDR]
    for ci in range(f * per_file, min(nch, (f + 1) * per_file)):
        lo, S, cp = chunks[ci]
        (ka, sa), (mb, sb) = splitA[ci], splitB[ci]
        part.append(f"def L{ci} : List (ℕ × ℕ) := {lst([f'({y}, {int(cnt_below[y])})' for y in cp], per=6)}\n\n")
        part.append(f"def sA{ci} : List ℕ := {lst([str(v) for v in sa], 10)}\n\n")
        part.append(f"def sB{ci} : List ℕ := {lst([str(v) for v in sb], 10)}\n\n")
        if not dev:
            part.append(f"theorem chunk{ci} : chkL (sieveW {lo} {S} ds) {lo} {S} {lo} "
                        f"{int(cnt_below[lo])} L{ci} = true := by\n  decide +kernel\n\n")
        part.append(f"theorem subA{ci} : (ptsOf fA {ka} sA{ci}).isSublist L{ci} = true := by decide +kernel\n\n")
        part.append(f"theorem subB{ci} : (ptsOf fB {mb} sB{ci}).isSublist L{ci} = true := by decide +kernel\n\n")
    part.append("end A262999\n")
    (DIR / f"C{f}.lean").write_text("".join(part), encoding="utf-8")

m = ["".join(f"import Proofs.A262999.C{f}\n" for f in range(NF)), "\n" + HDR]
for ci in range(nch):
    lo, S, _ = chunks[ci]
    c = int(cnt_below[lo])
    if dev:
        m.append(f"theorem good{ci} : GoodL L{ci} := sorry\n\n")
    elif ci == 0:
        m.append(f"theorem good0 : GoodL L0 :=\n  chkL_sound _ 1 {S} (testBit_sieveW_ds (by norm_num [NMax])) _ 1 0 chunk0 (by decide)\n\n")
    else:
        m.append(f"theorem good{ci} : GoodL L{ci} :=\n"
                 f"  chkL_sound _ {lo} {S} (testBit_sieveW_ds (by norm_num [NMax])) _ {lo} {c} chunk{ci}\n"
                 f"    (good{ci - 1} ({lo}, {c}) (by decide +kernel))\n\n")
# right-nested concatenations tA_i = sA_i ++ tA_{i+1}, built from the last chunk down
for X_, f_, split in (("A", "fA", splitA), ("B", "fB", splitB)):
    last = nch - 1
    m.append(f"def t{X_}{last} : List ℕ := s{X_}{last}\n\n")
    m.append(f"theorem gt{X_}{last} : GoodL (ptsOf {f_} {split[last][0]} t{X_}{last}) := good{last}.of_sub sub{X_}{last}\n\n")
    for ci in range(last - 1, -1, -1):
        a0, a1 = split[ci][0], split[ci + 1][0]
        m.append(f"def t{X_}{ci} : List ℕ := s{X_}{ci} ++ t{X_}{ci + 1}\n\n")
        m.append(f"theorem gt{X_}{ci} : GoodL (ptsOf {f_} {a0} t{X_}{ci}) := by\n"
                 f"  unfold t{X_}{ci}\n"
                 f"  rw [ptsOf_append, show {a0} + (s{X_}{ci}).length = {a1} from by decide +kernel]\n"
                 f"  exact (good{ci}.of_sub sub{X_}{ci}).append gt{X_}{ci + 1}\n\n")
m.append(f"/-- `vA[k] = π(k(k+1)/2)` for `k ≤ {K}`. -/\ndef vA : List ℕ := tA0\n\n")
m.append(f"/-- `vB[m] = π(m^2)` for `m ≤ {M}`. -/\ndef vB : List ℕ := tB0\n\n")
m.append("theorem goodA : GoodL (ptsOf fA 0 vA) := gtA0\n\ntheorem goodB : GoodL (ptsOf fB 0 vB) := gtB0\n\n")
m.append(open(HERE / "tail.lean", encoding="utf-8").read()
         .replace("@K@", str(K)).replace("@M@", str(M)).replace("@N@", str(N))
         .replace("@K0@", str(K0)).replace("@M0@", str(M0))
         .replace("@VA0@", str(vA[K0])).replace("@VB0@", str(vB[M0]))
         .replace("@VAK@", str(vA[K])).replace("@VBM@", str(vB[M])))
m.append("\nend A262999\n")
(DIR / "Main.lean").write_text("".join(m), encoding="utf-8")
if OUT.exists():
    OUT.unlink()  # the single-file timing test
print(f"K={K} M={M} D={D} points={len(pts)} chunks={nch} top={TOP} dev={dev} -> {DIR}")
