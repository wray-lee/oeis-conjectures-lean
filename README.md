# Conjectures from the OEIS, the Journal of Integer Sequences, INTEGERS, the Electronic Journal of Combinatorics, Communications in Mathematics, Involve, Theoretical Computer Science, the International Journal of Algebra and Computation, the Fibonacci Quarterly, the Journal of Combinatorics and the Australasian Journal of Combinatorics settled in Lean 4

This repository contains Lean 4 + Mathlib formalizations, checked by the Lean kernel, that settle conjectures and questions stated on OEIS pages and in articles of the *Journal of Integer Sequences*, *INTEGERS*, the *Electronic Journal of Combinatorics*, *Communications in Mathematics*, *Involve*, *Theoretical Computer Science*, the *International Journal of Algebra and Computation*, the *Fibonacci Quarterly*, the *Journal of Combinatorics*, the *Australasian Journal of Combinatorics* and *Mathematics of Computation*.

**OEIS:**

| Sequence | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| [A262999](https://oeis.org/A262999) (Z.-W. Sun, 2015) | "a(n) > 0 for all n > 1, and a(n) = 1 only for n = 3, 5, 7, 35, 37, 217, 7439, 10381." | **False.** a(7872413) = 1 |
| [A390815](https://oeis.org/A390815) (C. H. R. Dequatre, 2026) | "all terms are prime" and "for n >= 4 if sigma(n) does not divide n!, then n is a square" | **Both true** |
| [A001110](https://oeis.org/A001110) (I. N. Ianakiev, 2014) | "I conjecture that for n=2k+1 a(n) is deficient" | **False.** a(77224455) is abundant |
| [A258748](https://oeis.org/A258748) (R. Israel, 2015) | "It appears that a(n) is divisible by 24 for n > 1" | **False.** 12005000 is a term |
| [A230032](https://oeis.org/A230032) (2013) | "Is it true that 6 divides each term of the sequence?" | **No.** 3569485918 is a term |

**Journal of Integer Sequences:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| B. Reznick, [J. Integer Seq. 11 (2008), Article 08.4.1](https://cs.uwaterloo.ca/journals/JIS/VOL11/Reznick/reznick4.html) | "we conjecture that T(2^r;22,0) = T(2^r;27,0)" | **True** for all r; also the two companion equalities announced there for an unpublished paper |
| R. Flórez, R. A. Higuita, L. Junes, [J. Integer Seq. 17 (2014), Article 14.3.6](https://cs.uwaterloo.ca/journals/JIS/VOL17/Florez/florez3.html) | GCD property of the star of David of length l ≥ 4, with "Q depends only on l" | **False** for l = 4, 5, 6, 7: no Q works |
| A. M. Oller-Marcén, J. M. Grau, [J. Integer Seq. 14 (2011), Article 11.6.8](https://cs.uwaterloo.ca/journals/JIS/VOL14/Oller/oller3.html) | "If b is a square-free integer, then η(b,k) ≤ ⌊log_b k + 1⌋" | **False.** b = 2310, k = 2309 gives η = 2 |
| R. Davis, [J. Integer Seq. 20 (2017), Article 17.6.3](https://cs.uwaterloo.ca/journals/JIS/VOL20/Davis/davis6.html) | "If gcd(k,n) = 1, then G_{n,k}(q) = nq^{1−k}A_{n−1}(q)", and "it would be interesting to determine if a general formula exists" | **True** (formalized earlier in [trureturing #11024](https://github.com/the-omega-institute/trureturing/pull/11024)); new here: a formula for every k, G_{n,k} = (n!/(m!)^g) m^g q^{g−k} A_{m−1}^g with g = gcd(k,n), m = n/g |
| R. Meštrović, [J. Integer Seq. 17 (2014), Article 14.8.4](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.html) | "The congruence Σ_{i=0}^k (1+n(k+1−i)) C(2k+2,2i) S_{2i}(n) ≡ −1 (mod n³) is satisfied for all k ≥ 1 and even n." | **True** |
| P. Pongsriiam, [J. Integer Seq. 16 (2013), Article 13.9.1](https://cs.uwaterloo.ca/journals/JIS/VOL16/Pongsriiam/pong2.html) | Open Questions 3.1–3.3: is the sign of D(n) − Φ(n) alternating for all n ≥ 4 ("we do not have a proof for n ≥ 31"), does it change sign infinitely often, and what are limsup and liminf of (2^n − D(n))/(2^n − Φ(n))? | **Yes**, yes, and limsup = ∞, liminf = 0 |

**INTEGERS:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| W. J. Keith, [INTEGERS 20 (2020), #A78](https://math.colgate.edu/~integers/u78/u78.pdf) | Conjecture 1: "The divisibilities in Theorem 1 are strict, and in fact" P_{3k} ≡ (−2)^{k−1}(3(1−q³)·C(k+1,2) − 2) and P_{3k+1} ≡ (1+q+q²) Σ_{j=0}^{k} (3j+1)(−2)^j (mod (1+q+q²)²). Conjecture 2: "(1+q³+q⁶) ∥ P_N(q) if and only if N ≡ 7 (mod 9), and for any k ≥ 0, P_{3k} ≡ P_{3k+3} ≡ P_{3k+6} (mod (1+q³+q⁶))" | Conjecture 1 **true**. Conjecture 2: first sentence **true**; second sentence **false** as stated, and holds **exactly when 3 ∣ k** (complete classification). Also for every multiplicity bound m: Φ_{3^j} ∣ P_N iff 3 ∤ N and P_{3k} ≡ (1 − m)^{⌊k/3^{j−1}⌋} when 3^j ∣ m; the period modulo Φ_9 holds for all k iff m ≡ 1 (mod 9) |

**Electronic Journal of Combinatorics:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| É. Charlier, C. Cisternino, A. Massuir, [Electron. J. Combin. 28(3) (2021), #P3.12](https://doi.org/10.37236/9068) (arXiv:1910.08543), §10 | "whenever the base b is a prime power, i.e. b = q^p for some prime q, then the state complexity of mX_{b,c,M,R} + r is given by the formula Mk + ⌈z/p⌉" (c is "any digit in A_b") | **True** for every prime base and nonzero digit, and for b = q^p with p ∣ z; more generally sc = Mk + z for every base b, c ≠ 0, m = k·b^z with gcd(k, b) = 1. **False** as stated for c = 0 (b = 2, m = 1) and for b = 4, m = 2. **False** for every b = q^p with p ∤ z (c ≠ 0, gcd(k, q) = 1): the value is M(k + \|D\|) + ε + ⌊z/p⌋ with \|D\| ∈ {1, 2} and ε ∈ {0, 1} explicit, against the conjectured Mk + ⌊z/p⌋ + 1. For c ≠ 0, gcd(k, b) > 1 and B_b(k) ∣ b at m = k·b^j (b ∤ k) the value is M(K0 + |D|) + ε' + j with K0 = k / B_b(k) (B_b(k) the b-part of k), D and ε' explicit below. For the Rudin-Shapiro family in base 2 (block 11 counted with overlap, modulo M) at m = k·2^z with k odd, for z = 0 the value is M(k + 1) + 2[r > h] with h = (k − 1)/2, and for z ≥ 1 it is M(k + 1) + e(a) with a = ⌊r / 2^(z−1)⌋ and e(a) ∈ {z − 1, z, 2z, 2z + 2} explicit below, independent of R. For the same block count in base b ≥ 3 (block cc with c = b − 1) at m = k·b^z with gcd(k, b) = 1, for z = 0 the value is M(k + 1) + 2[r > t] with t = ⌊k(b − 1)/b⌋, and for z ≥ 1 it is M(k + 1) + z(1 + [a ≥ k(b − 1)]) + 2[a ≥ b(t + 1)] with a = ⌊r / b^(z−1)⌋, independent of R. For the repeated-digit block dd in base b ≥ 3 (1 ≤ d ≤ b − 1) at m = k·b^z with gcd(k, b) = 1, for z = 0 the value is M(k + 1) + M[t1 < t2 < k] + 2[t1 < r < t2] with t1 = ⌊kd/b⌋ and t2 = ⌊k(d+1)/b⌋, and for z ≥ 1 it is M(k + 1) + M[t1 < t2 < k] + 2[t1 < r0 < t2] + z(1 + [kd ≤ a < k(d+1)]) with r0 = ⌊r / b^z⌋ and a = ⌊r / b^(z−1)⌋, independent of R; this includes the block cc case above as d = b − 1. For the two-digit block de with distinct digits in base b ≥ 3 (d ≠ e, 1 ≤ d ≤ b − 1, 0 ≤ e ≤ b − 1) at m = k·b^z with gcd(k, b) = 1, the value is given by `scDE` below (two branches for e ≥ 1 and e = 0, with a correction only at the first multiplier step), independent of R. For the same block cc count in base b ≥ 3 at m = k·b^z with b ∤ k, gcd(k, b) > 1 and B_b(k) ∣ b (aligned), the value is M(K0 + 2) + e(r0) + [z ≥ 1]·z(1 + [⌊r / b^(z−1)⌋ ≥ k(b − 1)]) with K0 = k / B_b(k), r0 = ⌊r / b^z⌋ and e(r0) ∈ {0, 1, 2, 4} explicit below, independent of R |
| Q. V. Dao, J. Wellman, C. Yost-Wolff, S. W. Zhang, [Rowmotion orbits of trapezoid posets, Electron. J. Combin. 29(2) (2022), #P2.29](https://doi.org/10.37236/9769) (arXiv:2002.04810), Conjecture 6.3 | For every toggle-on-antichains-symmetric distribution on the order ideals of the trapezoid poset `T(a,b)`, the expected down-degree is `ab/(a+b)` | **Proved for `a = 4`, all `b ≥ 4`**, with an explicit certificate (`TrapezoidA4.expected_ddeg_eq`, `TrapezoidA4.ddeg_mesic`). The article proves `a ≤ 3`; a 2019 manuscript of the same authors states `a ≤ 4` with a finite check that it does not record. Open here: `a ≥ 5` |

**Communications in Mathematics:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| L. Mol, N. Rampersad, J. Shallit, [Commun. Math. 33(2) (2025), Paper no. 5](https://doi.org/10.46298/cm.12695) (arXiv:2301.06145), Conjecture 6.5 | "The paperfolding sequence has a Dyck factor of length n iff n is of the form 2^k − 2^i for 0 ≤ i < k." | **False** as written (n = 1, and the length 10 for the A014577 convention). **True** for the A014707 convention with 1 ≤ i < k. For A014577 the lengths are exactly the n with binary expansion 1^α(01)^j0^β, α, β ≥ 1. Also: at every such length the largest nesting depth of a Dyck factor is ⌊log₂ n⌋ |

**Involve:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| T. Ball, R. Chaiser, D. Dustin, T. Edgar, P. Lagarde, [Involve 12(7) (2019), 1241–1260](https://doi.org/10.2140/involve.2019.12.1241), Conjectures 4.3 and 4.4 | 4.3: "(1) For all n ≥ 1, we have T(n, 1) = T(n, f_n). (2) For all n and ℓ with T(n, ℓ) defined, we have T(n, ℓ) + T(n+1, ℓ) = T(n+3, ℓ)." 4.4: "there exist integers a_1, …, a_j and b_1, …, b_j such that S(L) = ⋃ [a_i, b_i]_z and the union is disjoint." | 4.3: **both true**; also an explicit description of Hz(n). 4.4: **true** as written (one-point intervals), **false** if every interval needs two distinct endpoints (n = 3). The maximal dominance intervals partition S(L): there are 2^e of them with 2^s elements each, and the endpoints are explicit |

**Theoretical Computer Science:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| R. A. Sulanke, [Three dimensional Narayana and Schröder numbers, Theoretical Computer Science 346(2–3) (2005), 455–468](https://doi.org/10.1016/j.tcs.2005.08.014), Conjecture 1, in the form of S. Elizalde, [arXiv:2501.07573v2](https://arxiv.org/abs/2501.07573), Conjecture 6.7; and Elizalde's Conjecture 6.9 | "On SYT(n³), each of the statistics st₁ = b₁,₂ + b₂,₂ + b₂,₃ − 2 and st₂ = b₁,₁ + b₁,₃ + b₂,₃ − 1 has a 3-Narayana distribution." and "There exist involutions α, δ : SYT(n³) → SYT(n³) with the following properties: …" | **Both true** (`conjecture_6_7_st1`, `conjecture_6_9_alpha`, `conjecture_6_9_delta`). The case st₂ is Elizalde's Proposition 6.8 |
| M. Jahannia, M. Mohammad-noori, N. Rampersad, M. Stipulanti, [Theoret. Comput. Sci. 918 (2022), 32–47](https://doi.org/10.1016/j.tcs.2022.03.019) (arXiv:2106.03202), Problem 52 | "Let c(h_ω) = (c_0, c_1, c_2, …) be the closed c-factorization of the m-bonacci word. For all m ≥ 3 and n ≥ 2m − 1, we conjecture that \|c_i\| = \|h^m_{i−m+1}\|." | **True** (read with i ≥ 2m − 1). For m ≥ 3 the closed c-factorization equals the c-factorization and is explicit; the threshold 2m − 1 is sharp. For m = 2 both closed c-factorizations (overlap allowed or not) are determined explicitly |

**International Journal of Algebra and Computation:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| M. Kinyon, I. M. Wanless, [Internat. J. Algebra Comput. 25(7) (2015), 1159–1177](https://doi.org/10.1142/S0218196715500356) (arXiv:1103.0054), Problem 1 | "Does there exist a loop (Q, ·, \\, /) satisfying the identities (vR1) and (xx)x = x(xx) = ε, but not (vR2)?" | **Yes.** An explicit loop of order 27 on (ℤ/3ℤ)³ |
| M. Kinyon, I. M. Wanless, [Internat. J. Algebra Comput. 25(7) (2015), 1159–1177](https://doi.org/10.1142/S0218196715500356) (arXiv:1103.0054), Problem 2 | "Does there exist a loop (Q, ·) satisfying the identities (vRL1), (vRL2) and (vRL3), but not (vRL4)?" | **Yes.** An explicit loop of order 81 on (ℤ/3ℤ)⁴ |
| M. Kinyon, I. M. Wanless, [Internat. J. Algebra Comput. 25(7) (2015), 1159–1177](https://doi.org/10.1142/S0218196715500356) (arXiv:1103.0054), Problem 6 | "Let (Q, ·) be a van Rees loop and fix c ∈ Q. Is (Q, ∘_c) a van Rees quasigroup?" | **No.** An explicit van Rees loop of order 81 on (ℤ/3ℤ)⁴ |

**Journal of Algebra and its Applications**

| Article | Question (verbatim excerpt) | Result |
|---|---|---|
| M. Kinyon, J. D. Phillips, P. Vojtěchovský, [J. Algebra Appl. 6 (2007), 1–20](https://doi.org/10.1142/S0219498807001990) (arXiv:math/0412390), Problem 5.8 | "For which abelian groups K and Steiner loops Q does there exist a nonflexible C-loop C with nucleus K and C/K = Q?" | **初等交换 2-群情形的完整 iff 判据，另附一个 32 阶例子。** 判据见下文 CLoop58.Criterion 小节；K ≅ (ℤ/2ℤ)²，Q ≅ (ℤ/2ℤ)³ 的例子见 32 阶例子小节。 |

**arXiv 预印本**

| 来源 | 先行结果摘要 | 本仓库结果 |
|---|---|---|
| L. Mella, A. Pasotti, [A conjecture on the Crazy Knight's Tour Problem](https://arxiv.org/abs/2311.09054v2) (arXiv:2311.09054v2), 式 (6.1) | 式 (6.1) 给出 k ≤ 245 中除 {205, 211, 217, 221, 225, 229, 237, 241} 外的可容许奇参数，并覆盖每个奇 n ≥ k。这里是该式的摘要。 | **八个残留参数的充分性成立。** 对这八个 k 及每个奇 n ≥ k，均存在 E 型解。必要性、其他 k 及完整猜想均不在本次形式化范围内。 |

**Fibonacci Quarterly:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| L. C. Hsu, P. J.-S. Shiue, Y. Wang, [Fibonacci Quart. 33(5) (1995), 392–397](https://doi.org/10.1080/00150517.1995.12429104), reporting conjectures made by D. Singmaster in 1992 | "namely, N(n)>1 for n>444, N(n)>2 for n>6324, and N(n)>3 for n>11874" | **The second and third are false.** N(27744) = 2 |

**Transactions on Combinatorics:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| M. A. Rashid, S. Ahmad, M. F. Hanif, M. K. Siddiqui, M. Naeem, [Trans. Comb. 9(4) (2020), 181-199](https://doi.org/10.22108/toc.2020.120375.1689), Open Problems 1 and 2 | "Fine the exact value of the zero-sum flow number for the categorical product of path Pn and cycle Cn with complete graph Kn." and the same sentence with "strong product", [sic: "Fine" in the original] | **2 and 3.** For n >= 2, m >= 3, p >= 2 the categorical product P_n x C_m x K_p has flow number 2 and the strong product has flow number 3; n = m = p >= 3 is the case asked for |

**Advances in Combinatorics:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| N. Beluhov, [Leaper Tours, Advances in Combinatorics 2022:4](https://doi.org/10.19086/aic.2022.4) (arXiv:2104.13017), Conjecture 2 | "The identity muVar = 2(a + b) holds for all pairs of parameters a and b with the exception of: (a) a = 1 and b = 2, when muVar = infinity; (b) a = 1 and b odd, when muVar = 2b; and (c) b - a = 1 and a >= 2, when muVar = 3(a + b)." [mu, infinity and >= are printed as symbols in the original] | **True** for all coprime `0 < a < b`: `muVar 1 2 = infinity`; odd `b >= 3` gives `muVar 1 b = 2b`; even `b >= 4` gives `muVar 1 b = 2b + 2 = 2(a + b)`; `b = a + 1` with `a >= 2` gives `muVar a (a + 1) = 3(2a + 1)`; and `a >= 2`, `b - a >= 2` gives `muVar a b = 2(a + b)` |
| N. Beluhov, [Leaper Tours, Advances in Combinatorics 2022:4](https://doi.org/10.19086/aic.2022.4) (arXiv:2104.13017), Conjecture 1 | "Suppose 2a > b, let d = b - a and alpha = floor(b/d). Then alpha(a + b) < muDiv <= alpha(a + b) + d when d >= 2, and muDiv = (alpha - 1)(a + b) + 1 when d = 1." [muDiv, alpha and the inequality signs are printed as symbols in the original] | **The conjecture holds for the cases proved here.** For `d = 1` and `a >= 2`, `muDiv a (a + 1) = a(2a + 1) + 1`. For `d >= 2`, with `a < b < 2a` and `gcd(a, b) = 1`, `alpha(a + b) < muDiv a b <= alpha(a + b) + d` where `alpha = floor(b / (b - a))` and `d = b - a`. The case `a = 1`, `muDiv 1 2 = 4`, is Lemma 4 of Beluhov and is not formalized here |
| N. Beluhov, [Leaper Tours, Advances in Combinatorics 2022:4](https://doi.org/10.19086/aic.2022.4) (arXiv:2104.13017), Conjecture 3 | "Suppose that 2a > b. Let d = b - a and alpha = floor(b/d). Suppose, furthermore, that alpha is even and that a mod d = b mod d > d/2. Then the projection graph (a, b, 2*alpha*b - d) admits a unique tour." [alpha and the inequality signs are printed as symbols in the original; the extracted text drops every alpha sign, and the size 2*alpha*b - d is restored from the construction that follows the conjecture] | **Existence holds for every even `alpha`** (without the condition `a mod d > d/2`): for `a < b < 2a` and `gcd(a, b) = 1`, `Pi(a, b, 2*alpha*b - d)` with `d = b - a` and `alpha = b / d` even has a tour. **Uniqueness holds for every even `alpha`** under `a mod d > d/2`, so the conjecture holds as stated (`unique_tour_conj3`) |

**Journal of Combinatorics:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| S. Butler, R. Graham, [J. Comb. 1(2) (2010), 121–139](https://doi.org/10.4310/joc.2010.v1.n2.a3) (arXiv:1003.4422), Conjecture 1 | "The shuffling weight function produced by the algorithm is symmetric." | **False.** For (k, n) = (6, 32), φ(0) + φ(191) = 14 but φ(38) + φ(153) = 13 |

**Australasian Journal of Combinatorics:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| J. Krull, L. Pudwell, E. Redmon, A. Reimer-Berg, Packing patterns in symmetric words, Australas. J. Combin. 84(2) (2022), 238–257, p. 250 | "We conjecture that for all n there exists a layered π such that ππ^r is 1423-optimal" | **False for every n ≥ 10** (`not_layered_optimal_all`, `exists_better_of_layered`). Explicit n = 10 counterexample: p = (1,8,7,6,5,4,3,9,2,10) gives 296 copies of 1423 in pp^r, every layered q at most 294 |

**Journal of Combinatorial Theory, Series A:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| I. Aedo, U. Grimm, N. Mañibo, Y. Nagai, P. Staynova, [Monochromatic arithmetic progressions in automatic sequences with group structure, J. Combin. Theory Ser. A 203 (2024), 105831](https://doi.org/10.1016/j.jcta.2023.105831) (arXiv:2302.12908), §3.4.1 (after Proposition 30); and O. G. Parshina, [On arithmetic index in the generalized Thue–Morse word, WORDS 2017](https://arxiv.org/abs/1811.03884), Theorem 1 | "We conjecture that the lower bounds given in Proposition 30 are actually exact values." (Namely `A(L^n − 1) = L^n + 2L` if `L ∣ n` and `L^n` otherwise, and `max_{1 ≤ d < L^n} A(d) = A(L^n − 1)`, for every fixed point of the length-`L` generalized Thue–Morse substitution.) | **True for every integer `L ≥ 2` and `n ≥ 1`** (`GTMAP.gtm_ap_exact`, `GTMAP.gtm_ap_upper_lt`, `GTMAP.gtm_ap_max_all_diff`, plus overlap-freeness `GTMAP.gtm_overlap_free`, extending Parshina's prime-alphabet Theorem 1 to all composite alphabets `L`) |

**Theoretical Computer Science:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| B. Sobolewski, [On monochromatic arithmetic progressions in binary words associated with pattern sequences, Theoretical Computer Science 1018 (2024), 114815](https://doi.org/10.1016/j.tcs.2024.114815) (arXiv:2204.05287v2, §6), Conjecture 3 | "For all d ≥ 1 we have A_t(d) ≤ d + 5. Moreover, equality occurs if and only if d = 2^k − 1 for some even k ≥ 2." | **True for every integer `d ≥ 1`** (`SobolewskiConj3.sobolewski_conjecture_3`, `SobolewskiConj3.thueMorse_ap_le_add_five`, `SobolewskiConj3.thueMorse_ap_le_add_four_of_not_even_mersenne`), for every binary Thue–Morse fixed point |

**Mathematics of Computation:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| A. Adams, J. Elder, N. Lafrenière, E. McNicholas, J. Striker, A. Welch, [Cyclic sieving on permutations: An analysis of maps and statistics in the FindStat database, Mathematics of Computation 96(363) (2027), 471–508](https://doi.org/10.1090/mcom/4166) (published online 12 Dec 2025; arXiv:2402.16251v2, §6.3), Conjecture 6.39 (v1: Conjecture 5.38) | "For n ≥ 2 even, the number of inversions of distance at most 3 (Statistic 494) exhibits the cyclic sieving phenomenon under involutions without fixed points." | **False at `n = 30`.** `FindStat494.altSum 30 ≡ 10 (mod 31)`, hence `altSum 30 ≠ 0` (`FindStat494.altSum_30_mod_31`, `altSum_30_ne_zero`, `refute_csp_30`, `not_csp_complement_30`, `not_conjecture_6_39`) |
| J. Elder, N. Lafrenière, E. McNicholas, J. Striker, A. Welch, [Homomesies on permutations: An analysis of maps and statistics in the FindStat database, Mathematics of Computation 93(346) (2024), 921–976](https://doi.org/10.1090/mcom/3866) (arXiv:2206.13409), Problem 4.36 | "Characterize the permutation patterns that are homomesic for the Lehmer code rotation." | **Answered in part.** Linear classification of the classical and `a-bc` patterns of length 3 for `n ≥ 6` and of the consecutive patterns of length 3 for `n ≥ 4`; no single classical or consecutive pattern of length 4 is homomesic for `n ≥ 4`; no single vincular pattern of length `k ≥ 4` is homomesic for any `n ≥ k`, with any adjacency mask (`LehmerHomomesy.vincular_single_not_homomesic`, `classical3_linear_homomesic_iff`, `vincA_BC_linear_homomesic_iff`, `consec3_linear_homomesic_iff`, `not_homomesic_single_at_len`). For linear combinations of classical patterns of length `k`, the dimension of the homomesic space is `∑ r, C(k+1-r, 2r)` for all large `n` (`LehmerLim.finrank_homSpace_eventually`). For vincular patterns of length `k` with only the last two letters adjacent it is at least `k` for all `n ≥ k ≥ 3` (`LehmerAdj.le_finrank_homSpaceV`) and equal to `k` for all large `n` (`LehmerLim.finrank_homSpaceV_eventually`). Open: the dimension for other adjacency masks |
| A. Adams, J. Elder, N. Lafrenière, E. McNicholas, J. Striker, A. Welch, [Cyclic sieving on permutations: An analysis of maps and statistics in the FindStat database, Mathematics of Computation 96(363) (2027), 471–508](https://doi.org/10.1090/mcom/4166) (arXiv:2402.16251v2), Remark 2.1, on toric promotion | "it is an open question whether the map exhibits homomesy with any permutation statistics." | **Yes, for the path.** Complete classification of the homomesic combinations of the pair statistics on the labels `2..n`, and homomesic combinations of classical pattern counts of every length `k ≥ 4`, with the dimension of the pair part for all `n ≥ k + 2` (`ToricPromotionPath.pair_combination_homomesic_iff`, `pattern_translate_homomesic`, `pattern_family_homomesic`, `pattern_pair_finrank`) |

**arXiv preprints:**

| Article | Conjecture (verbatim excerpt) | Result |
|---|---|---|
| E. Lipka, M. Ulas, A Fibonacci type sequence with Prouhet-Thue-Morse coefficients, arXiv:2109.15243v1 (2021), Conjecture 5.5 | "The sequence (a(n))_{n∈ℕ} is 2-automatic", where a(n) = ⌊\|h_n\|/\|h_{n−1}\|⌋ | **True** (the 2-kernel is finite; a(n) is set to 0 at n = 0, 1, 4, where h_{n−1} = 0 or does not exist) |
| E. Lipka, M. Ulas, A Fibonacci type sequence with Prouhet-Thue-Morse coefficients, arXiv:2109.15243v1 (2021), Conjecture 5.6 | Global bound \|h_n\| ≥ (2/7)\|h_{n−1}\| for n ≥ 4; pointwise bounds \|h_{2^k n+i+1}\| ≥ C_{k,i}\|h_{2^k n+i}\| with listed constants C_{0,0}=C_{1,0}=2/7, C_{2,0}=C_{3,0}=2/3, C_{4,0}=C_{5,0}=64/83, C_{6,0}=C_{7,0}=52071130/67519091; and liminf_{n→∞} \|h_{2^k n+i+1}\|/\|h_{2^k n+i}\| = C_{k,i} for k ≥ 1 | **Global bound true** (equality iff n = 15). **Pointwise part false** at (k,i,n)=(0,0,2) and (1,0,1), and **true** for all n ≥ 0 at all six remaining listed constants C_{2,0}–C_{7,0}. **Liminf equality false** for all seven listed k = 1, …, 7 at i = 0 (strict rational tail bounds B_k > C_{k,0}) |
| M. Kinyon, J. D. Phillips, Loops with squares in two nuclei, arXiv:2510.19961v2 (2025), Problem 5.6 | "Does there exist an AIP loop with left nuclear and commuting squares but without endomorphic squaring?" | **Yes.** An explicit loop of order 24 |
| M. Kinyon, J. D. Phillips, Loops with squares in two nuclei, arXiv:2510.19961v2 (2025), Problem 5.8 | "Does there exist a left nuclear square loop with endomorphic squaring but not satisfying the AIP?" | **Yes.** An explicit loop of order 12 |
| M. Kinyon, J. D. Phillips, Loops with squares in two nuclei, arXiv:2510.19961v2 (2025), Problem 5.11 | "Does there exist a loop with left nuclear and commuting squares, endomorphic squaring and the AIP, but without middle nuclear squares?" | **Yes.** An explicit loop of order 16 |

All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The source has no `sorry`, no `native_decide` and no custom `axiom`. The large computations use `decide +kernel`; a few small finite checks use plain `decide`. Both forms are checked by the kernel.

## A262999

a(n) is the number of ordered pairs (k, m) with k, m > 0 and n = π(k(k+1)/2) + π(m²).

```lean
theorem A262999.pairSet_eq : pairSet 7872413 = {(15015, 4749)}
theorem A262999.a_eq_one : a 7872413 = 1
theorem A262999.not_conjecture : ¬ Conjecture                -- the list as printed on OEIS
theorem A262999.not_conjectureWith590 : ¬ ConjectureWith590  -- the list with 590 added
```

The OEIS entry's own example line gives a(590) = 1, but the printed list leaves 590 out. That omission is a typo, not a mathematical counterexample. `ConjectureWith590` adds 590 to the list, and n = 7872413 refutes it as well. So the refutation does not rely on the typo.

The only representation is 7872413 = π(112732620) + π(22553001), where 112732620 = 15015·15016/2 and 22553001 = 4749².

**How the proof works.**
- Prime counts at every needed point are certified by a windowed bitmask sieve. The sieve runs in the kernel over 275 windows up to 1.4·10⁸.
- A two-pointer merge with a soundness proof (`walk_sound`) then rules out every other pair.
- The sieve and popcount infrastructure is copied from Neal Patel's [A262995 refutation](https://github.com/thatnealpatel/proofs) ([source file at commit e0c9810](https://github.com/thatnealpatel/proofs/blob/e0c9810910fd2faa896326257d0a7b95216756cc/Proofs/Sorry/NumberComplexity/A262995Refutation.lean); MIT licence, full notice in `LICENSE-patel-MIT.txt`). The copied code is marked in `Proofs/A262999/Basic.lean`.

**Computational data (not formalized):**
- `search.c` was run as `./search 23000000000`, sieving to 2.3·10¹⁰. It checks every n with 2 ≤ n ≤ π(2.3·10¹⁰) − 1 = 1,008,309,543.
- The values with a(n) = 1 that it reports are 3, 5, 7, 35, 37, 217, 590, 7439, 10381, 7872413 and 75179236.
- It reports no n with a(n) = 0. The positivity clause stays open: this is an unformalized search, not a proof.
- `scripts/a262999/verify_one.py` independently recounts single values with `sympy.primepi`. It confirms a(590) = 1, a(10381) = 1, a(7872413) = 1 and a(75179236) = 1, the last with the unique pair (53948, 6517).

## A390815

```lean
theorem A390815.terms_prime (n : ℕ) (h : 1 < ((n ! : ℚ) / (σ 1 n : ℚ)).den) :
    ((n ! : ℚ) / (σ 1 n : ℚ)).den.Prime
theorem A390815.square_of_not_dvd (n : ℕ) (hn : 4 ≤ n) (h : ¬ σ 1 n ∣ n !) : IsSquare n
theorem A390815.not_dvd_iff (n : ℕ) (hn : 0 < n) : ¬ σ 1 n ∣ n ! ↔ n = 3 ∨ (σ 1 n).Prime
```

The terms of A390815 are the reduced denominators of n!/σ(n) that exceed 1. `terms_prime` says that every such denominator is prime, which is exactly the claim "all terms are prime".

`not_dvd_iff` is the characterization recorded without proof in a comment on [A325436](https://oeis.org/A325436). Both conjectures follow from it. We found no published proof of it, but we do not claim priority: the result is elementary, and the contribution here is a checked formalization. The argument is elementary: induction over coprime factorizations, plus a separate treatment of prime powers.

## A001110

a(n) = A001109(n)², where A001109 is s(0) = 0, s(1) = 1, s(n+2) = 6s(n+1) − s(n).

```lean
theorem A001110.a_N_abundant : Nat.Abundant (a N)           -- N = 77224455, odd
theorem A001110.not_conjecture : ¬ ∀ k, Nat.Deficient (a (2 * k + 1))
```

A 2016 comment on the OEIS page argues the conjecture is true; a Nov 2026 comment by Scott M. Foltz points out that the argument fails (a(9) already has four distinct prime factors) and that the conjecture stays open beyond odd n ≤ 121.

**How the proof works.**
- s is a divisibility sequence: s(m) divides s(mk). This comes from the addition formula s(m+n+1) = s(m+1)s(n+1) − s(m)s(n).
- N = 77224455 = 3³·5·7·11·17·19·23 = lcm(3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27). For 25 primes p, the kernel checks that p divides s(z) for some z ≤ 27 with z | N, so p² divides a(N).
- The 25 squares are pairwise coprime, so their product D divides a(N), and σ(D)/D = ∏(1 + 1/p + 1/p²) ≈ 2.000999 > 2. Mathlib's `Nat.Abundant.of_dvd` finishes.

N is not claimed to be the least counterexample. `scripts/a001110/leandata.py` chooses the certificate; `scripts/a001110/minn.py` shows by the same argument (87 primes below 2·10⁵, bound 2.0203) that a(135135) is abundant too. That second value is computation only, not formalized.

## A258748

A258748 lists the numbers k such that σ(k) divides Fibonacci(k).

```lean
theorem A258748.sigma_dvd_fib : σ 1 k ∣ Nat.fib k          -- k = 12005000
theorem A258748.not_conjecture : ¬ ∀ n, 1 < n → σ 1 n ∣ Nat.fib n → 24 ∣ n
```

k = 12005000 = 2³·5⁴·7⁴ is not divisible by 3, so it is not divisible by 24. σ(k) = 32813715 = 3·5·11·71·2801, and each of these primes has its Fibonacci entry point (4, 5, 10, 70, 700) dividing k.

**How the proof works.** σ(k) comes from multiplicativity. F(k) mod σ(k) is computed in `ZMod 32813715` by binary fast doubling (`Nat.fib_two_mul`, `Nat.fib_two_mul_add_one`). The function is proved correct for all n < 2^f and then evaluated for n = k with `decide +kernel` in 24 steps.

**Computational data (not formalized):** `scripts/a258748/srch.c` (segmented sieve for σ, fast doubling mod σ) reproduces the 1000 terms of the b-file up to 4737360. Up to 10⁹ it finds 22221 terms, and 12005000 is the only one not divisible by 24, so it is the smallest counterexample.

## A230032

A230032 lists the numbers n with φ(σ(n)) + σ(φ(n)) < n. The 1000 terms in the b-file (up to 98489154) are all multiples of 6, and the entry asks whether 6 divides every term.

```lean
theorem A230032.n_mem : Nat.totient (σ 1 n) + σ 1 (Nat.totient n) < n      -- n = 3569485918
theorem A230032.not_all_div_six : ¬ ∀ m, Nat.totient (σ 1 m) + σ 1 (Nat.totient m) < m → 6 ∣ m
```

n = 2p with p = 1784742959 a safe prime ((p − 1)/2 = 892371479 is prime) and p + 1 = 2⁴·3·5·7·11·13·17·19·23. Then σ(n) = 3(p + 1) has many small prime factors, so φ(σ(n)) = 875888640 is small; φ(n) = 2q and σ(φ(n)) = 3(q + 1) = 2677114440. The sum 3553003080 is below n, and 3 ∤ n.

The construction adapts M. F. Hasler's criterion for terms of the form 6p (in the entry) to the form 2p. `scripts/a230032/cons.py` searches p = 223092870·t − 1 and finds t = 8 first. The proof computes σ and φ from these factorizations; the two primality facts are proved by `norm_num`. n is not claimed to be the least term not divisible by 6.

## JIS 08.4.1: Reznick's conjecture on Stern's sequence modulo 22 and 27

Let s be Stern's diatomic sequence (s(0) = 0, s(1) = 1, s(2n) = s(n), s(2n+1) = s(n) + s(n+1)) and T(N;d,i) = |{n : 0 ≤ n < N, s(n) ≡ i mod d}|. Reznick writes: "It will be proved in [rez2] that T(2^r;4,0) = T(2^r;5,0), T(2^r;6,0) = T(2^r;9,0) = T(2^r;11,0); we conjecture that T(2^r;22,0) = T(2^r;27,0). (The latter is true for r ≤ 19.)" The reference [rez2] is listed as in preparation; we did not find it published, nor any later proof of these equalities.

```lean
theorem JIS0841.conjecture : ∀ r, T (2^r) 22 0 = T (2^r) 27 0
theorem JIS0841.four_five : ∀ r, T (2^r) 4 0 = T (2^r) 5 0
theorem JIS0841.six_nine : ∀ r, T (2^r) 6 0 = T (2^r) 9 0
theorem JIS0841.nine_eleven : ∀ r, T (2^r) 9 0 = T (2^r) 11 0
```

**How the proof works.**
- Encode the pair (s(n) mod d, s(n+1) mod d) as a code below d². The Stern recurrences send the code of n to L(code) for 2n and R(code) for 2n+1, where L(i,j) = (i, i+j) and R(i,j) = (i+j, j).
- Splitting n < 2^(r+1) into even and odd n gives T(2^r;d,0) = (A^r u)(code of 0), where (Aφ)(t) = φ(L t) + φ(R t) and u marks the codes with first component 0.
- For d = 22 and 27 the functions ψ_k = A^k u satisfy ψ_13 = Σ_{j<13} c_j ψ_j at every code, with c = (-64, 96, -32, -16, 28, -30, 32, -27, 22, -15, 10, -7, 4). The kernel checks this on explicit tables of ψ_0, …, ψ_13, each verified to be A applied to the previous one. By linearity both sequences satisfy the same order-13 recurrence, and their first 13 values agree.
- The characteristic polynomial is (x−2)(x−1)(x+1)(x²−2x+2)(x²+x+2)(x⁶−x⁵+x⁴−x³+2x²−4x+8).
- The companion equalities work the same way, with order 5 (c = (-4, 4, 1, -3, 3)) for d = 4, 5 and order 7 (c = (-8, 8, 2, -4, 3, -3, 3)) for d = 6, 9, 11.
- The tables are generated by `scripts/jis-08-4-1/gen_lean_data2.py` and `gen_companion.py`.

**Computational data (not formalized):** `scripts/jis-08-4-1/census.py` compares T(2^r;d,0) for 2 ≤ d < d' ≤ 100 and r ≤ 60. The only coincidences are the classes {4, 5}, {6, 9, 11} and {22, 27}, consistent with Reznick's remark that these exhaust the coincidences for N_i ≤ 128 (`results.json`).

## JIS 14.3.6: the GCD conjecture for generalized stars of David

G_1 = a, G_2 = b, G_n = G_{n−1} + G_{n−2}. The star of David of length l whose vertex a_2 sits at diagonal coordinates (m, n), with n > 2(l−1), has vertices a_1 = G_{m+(l−1)}G_{n−2(l−1)}, a_2 = G_mG_n, a_3 = G_{m+2(l−1)}G_{n−(l−1)} and b_1 = G_mG_{n−(l−1)}, b_2 = G_{m+2(l−1)}G_{n−2(l−1)}, b_3 = G_{m+(l−1)}G_n. The conjecture (Section 6 of the article), with d = gcd(a,b), a' = a/d, b' = b/d and G' built from (a', b'):

> gcd(G'_{m+i}, G'_{n−i}, Q) ≠ Q for i = 0, …, 2(l−1) if and only if gcd(a_1,a_2,a_3) = gcd(b_1,b_2,b_3), where Q depends only on l.

The article tabulates empirical values of Q (16 for l = 4).

```lean
theorem JIS1436.not_conjecture_four : ¬ Conjecture 4
theorem JIS1436.not_conjecture_five : ¬ Conjecture 5
theorem JIS1436.not_conjecture_six : ¬ Conjecture 6
theorem JIS1436.not_conjecture_seven : ¬ Conjecture 7
```

`Conjecture l` quantifies Q existentially, as in the article. It restricts to a, b, m > 0, which only weakens the statement, so refuting it refutes the article's version.

**How the proof works (l = 4).** Take a = b = 1, so G = G' = F.
- At (m, n) = (6, 18) the vertex gcds are 32 and 16. So the left side must fail, and Q divides one of the endpoint gcds gcd(F_{6+i}, F_{18−i}) = 8, 1, 21, 2, 1, 1, 144.
- At (m, n) = (7, 17) both vertex gcds are 1. So the left side must hold, and Q divides neither 21 nor 144.
- Each of 8, 1, 2, 144 divides 144, which leaves no possible Q.

The same argument, packaged as `not_conjecture_of_cert`, uses one instance with unequal vertex gcds plus, for each endpoint gcd D_i, one instance with equal vertex gcds and an endpoint gcd divisible by D_i. Certificates are found by `scripts/jis-14-3-6/cert.py`; l = 6 uses (a, b) = (2, 1).

## JIS 11.6.8: trailing zeros of b^k! for square-free b

Z_b(n) is the number of trailing zeros of n! in base b, ϑ(b) = lim Z_b(n)/n, α(b,k) = ⌊ϑ(b)b^k⌋ − Z_b(b^k) and η(b,k) = ⌊log_b α(b,k) + 1⌋. When ϑ(b) has a finite base-b expansion, the article reads ⌊ϑ(b)b^k⌋ as ϑ(b)b^k − 1. The article proves η(b,k) ≤ ⌊log_b k + 1.21⌋ for square-free b and ends with:

> If b is a square-free integer, then η(b,k) ≤ ⌊log_b k + 1⌋.

```lean
theorem JIS1168.not_conjecture : ¬ Conjecture
theorem JIS1168.not_conjectureFloor : ¬ ConjectureFloor
```

`Conjecture` uses the article's convention, written as ⌈x⌉ − 1. `ConjectureFloor` uses the plain floor. In both, Z_b(n) is `multiplicity b n!`, and ϑ(b) is any real limit of Z_b(n)/n. Both add the hypotheses b ≥ 2, k ≥ 1 and α > 0, which only weaken the statement.

**The counterexample.** b = 2310 = 2·3·5·7·11 and k = 2309.
- Legendre's sums decrease in the prime, so Z_2310(n) is the exponent of 11 in n!, which is (n − s_11(n))/10. Here s_11 is the base-11 digit sum. This gives ϑ(2310) = 1/10, proved as a limit.
- s_11(2310^2309) = 25700, computed by the kernel. So Z_2310(2310^2309) = (2310^2309 − 25700)/10, and α = 2569 (2570 with the plain floor).
- 2310 ≤ α < 2310², so η = 2. But ⌊log_2310 2309 + 1⌋ = 1.

For b = 2310 the smallest failing k is 2057, where α = 2324 (`scripts/jis-11-6-8/indep.py`, an independent check by direct Legendre sums; not formalized). We did not determine the smallest failing b.

## JIS 17.6.3: Davis's polynomials G_{n,k}

For σ = a_1 ⋯ a_n, des_k(σ) is the number of i ≤ n − k with a_i > a_{i+k}. The article studies G_{n,k}(q) = Σ_{σ ∈ S_n} q^{des_k(σ) − des_{n−k}(σ)}, conjectures

> If gcd(k,n) = 1, then G_{n,k}(q) = nq^{1−k}A_{n−1}(q).

and asks: "For which values of n,k does there exist a closed formula for G_{n,k}(q), and what is the formula?" Here A_m(q) = Σ_{τ ∈ S_m} q^{des τ} is the Eulerian polynomial.

```lean
theorem JIS1763.conjecture : Conjecture
theorem JIS1763.general (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    G n k = ((n.factorial / (n / Nat.gcd k n).factorial ^ Nat.gcd k n *
        (n / Nat.gcd k n) ^ Nat.gcd k n : ℕ) : ℤ[T;T⁻¹]) *
      T ((Nat.gcd k n : ℤ) - k) * toLaurent (eulerian (n / Nat.gcd k n - 1)) ^ Nat.gcd k n
```

`general` is the formula G_{n,k}(q) = (n!/(m!)^g) · m^g · q^{g−k} · A_{m−1}(q)^g with g = gcd(k,n) and m = n/g, as an identity of Laurent polynomials. For g = 1 it is the conjecture. It agrees with every entry of the article's table once A_9 in the n = 9 column is read as A_8.

**Prior work.** The coprime case (the conjecture itself) was formalized first by the Omega Institute's trureturing project, [pull request #11024](https://github.com/the-omega-institute/trureturing/pull/11024), merged 2026-09-28; `JIS1763.conjecture` is an independent proof of the same statement. The formula for general gcd(k,n), which answers the article's question, is not in that work. The cyclic descent identity used below is Petersen's Proposition 1.1 in "Cyclic descents and P-partitions", J. Algebraic Combin. 22 (2005), [arXiv:math/0405479](https://arxiv.org/abs/math/0405479).

**How the proof works.**
- des_k(σ) − des_{n−k}(σ) = cyc_k(σ) − k, where cyc_k(σ) counts i ∈ ℤ/n with a_{i+k} < a_i.
- (r, t) ↦ r + tk identifies {0, …, g−1} × ℤ/m with ℤ/n, so cyc_k(σ) is the sum of the cyclic descents of g words of length m.
- Permuting positions inside each word is a bijection of S_n. Averaging over these permutations, each word contributes Σ_{β ∈ S_m} q^{cdes β} = m q A_{m−1}(q), because cyclic descents of a word depend only on its relative order.
- That last identity (Petersen's Proposition 1.1) holds because every permutation is a unique rotation of one with its smallest value first.

`scripts/jis-17-6-3/general.py` checks the formula by brute force for all 1 ≤ k < n ≤ 9 (not formalized).

## JIS 14.8.4: Meštrović's congruence modulo n³ for even n

S_k(n) = 1^k + 2^k + ⋯ + (n−1)^k, as in the body of the article. (The abstract writes 1^k + ⋯ + n^k, but every statement and proof uses n − 1, for instance S_0(n) = n − 1.) Proposition 17 of the article proves 2X ≡ −2 (mod n³) for X = Σ_{i=0}^k (1+n(k+1−i)) C(2k+2,2i) S_{2i}(n), which gives X ≡ −1 for odd n (Remark 18). Conjecture 19 (Conjecture 2.17 in arXiv:1211.4570) reads:

> The congruence Σ_{i=0}^k (1+n(k+1−i)) C(2k+2,2i) S_{2i}(n) ≡ −1 (mod n³) is satisfied for all k ≥ 1 and even n.

```lean
def JIS1484.S (k n : ℕ) : ℕ := ∑ j ∈ Finset.Ico 1 n, j ^ k
theorem JIS1484.congr_all (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (k + 1),
      (((1 + n * (k + 1 - i)) * Nat.choose (2 * k + 2) (2 * i) * S (2 * i) n : ℕ) : ℤ)) ≡ -1
      [ZMOD (n : ℤ) ^ 3]
theorem JIS1484.conjecture (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) (he : Even n) : ...  -- same congruence
theorem JIS1484.congr_216 (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (k + 1),
      ((((2 * k + 2).choose (2 * i) + n * (k + 1) * (2 * k + 1).choose (2 * i)) *
        S (2 * i) n : ℕ) : ℤ)) ≡ -1 [ZMOD (n : ℤ) ^ 3]
```

`k + 1 - i` is truncated subtraction, which agrees with ordinary subtraction for i ≤ k. `congr_216` is the halved form of the article's second congruence (2.16). Its sum equals X term by term because (k+1−i) C(2k+2,2i) = (k+1) C(2k+1,2i).

**How the proof works.** Write D_i = 2S_{2i+1} − (2i+1) n S_{2i}.
- Telescoping (j+1)^{2k+2} − j^{2k+2} over 1 ≤ j ≤ n−1 gives 2X + 2 = 2n^{2k+2} − Σ_i C(2k+2,2i+1) D_i, and D_0 = 0.
- Pairing j with n − j gives D_i ≡ −i(2i+1) n² S_{2i−1} (mod n³) and n ∣ 2S_{2i−1}.
- C(2k+2,2i+1) is even, and (k+1) C(2k+1,2i) i is even by Lucas's theorem modulo 2. Together these give 2n³ ∣ C(2k+2,2i+1) D_i for i ≥ 1, so n³ ∣ X + 1.

The article's own argument gives only n³ ∣ 2X + 2. The parity step is what removes the factor 2 for even n.

## JIS 13.9.1: relatively prime subsets, D(n) versus Φ(n)

For a finite set A of positive integers, A is relatively prime if gcd(A) = 1, and relatively prime to n if gcd(A ∪ {n}) = 1. The article counts subsets of {1, …, n}:
- f(n): relatively prime subsets (OEIS A085945);
- Φ(n): nonempty subsets relatively prime to n (OEIS A038199);
- D(n) = Σ_{d ∣ n} f(d) (OEIS A224840).

Its Table 1 shows that D(n) − Φ(n) alternates in sign for 4 ≤ n ≤ 15, and Comment 3 asks:

> 3.1 Does (commenteq) hold for all n≥4? We check that (commenteq) holds for 4≤n≤30. But we do not have a proof for n≥31. It is possible that (commenteq) does not hold for some n≥31. In this case, we may ask a weaker question:
> 3.2 Does D(n)−Φ(n) change sign infinitely often?
> 3.3 Can we say something about limsup (2^n−D(n))/(2^n−Φ(n)), liminf (2^n−D(n))/(2^n−Φ(n)), Σ_{n≤N} (2^n−D(n))/(2^n−Φ(n)), or Σ_{n≤N} (2^n−Φ(n))/(2^n−D(n))?

(The article's Note 2 swaps the OEIS numbers of f and Φ; its own Comment 1 matches the numbers given here.)

```lean
def JIS1391.f (n : ℕ) : ℕ := ((Finset.Icc 1 n).powerset.filter (fun A => A.gcd id = 1)).card
def JIS1391.Φ (n : ℕ) : ℕ := ((Finset.Icc 1 n).powerset.filter
  (fun A => A.Nonempty ∧ (insert n A).gcd id = 1)).card
def JIS1391.D (n : ℕ) : ℕ := ∑ d ∈ n.divisors, f d
theorem JIS1391.conjecture (n : ℕ) (hn : 4 ≤ n) :
    (Even n → Φ n < D n) ∧ (Odd n → D n < Φ n)
theorem JIS1391.sign_changes (N : ℕ) : ∃ n, N ≤ n ∧ Φ n < D n ∧ D (n + 1) < Φ (n + 1)
theorem JIS1391.ratio_even (M : ℕ) :
    ∃ N, ∀ n ≥ N, Even n → M * (2 ^ n - D n) < 2 ^ n - Φ n
theorem JIS1391.ratio_odd (M : ℕ) :
    ∃ N, ∀ n ≥ N, Odd n → M * (2 ^ n - Φ n) < 2 ^ n - D n
```

`conjecture` answers 3.1 and `sign_changes` answers 3.2. Both D(n) and Φ(n) are at most 2^n − 1, so the ratio r(n) = (2^n − D(n))/(2^n − Φ(n)) is positive. `ratio_even` says r(n) → 0 along even n, and `ratio_odd` says r(n) → ∞ along odd n. Hence liminf r(n) = 0 and limsup r(n) = ∞, which answers the first half of 3.3. Both partial sums in 3.3 therefore diverge, because each has unbounded terms. This last consequence is not stated in Lean.

**How the proof works.** Group nonempty subsets A ⊆ {1, …, n} by g = gcd(A). Dividing by g is a bijection, so the group with gcd g has f(⌊n/g⌋) elements. Since gcd(A ∪ {n}) = gcd(g, n),
- Φ(n) = Σ_{g ≤ n, gcd(g,n) = 1} f(⌊n/g⌋);
- D(n) = Σ_{g ∣ n} f(n/g).

Both sums contain the term f(n) for g = 1, and 2^{m−1} ≤ f(m) ≤ 2^m − 1.
- **Odd n ≥ 11.** The Φ-sum contains g = 2, which gives at least 2^{⌊n/2⌋−1}. The other D-terms come from distinct divisors g ≥ 3, so they total less than 2^{⌊n/3⌋+1} ≤ 2^{⌊n/2⌋−1}.
- **Even n ≥ 10.** The D-sum contains g = 2, which gives at least 2^{n/2−1}. Every g ≥ 2 coprime to n is odd, so g = 3, g = 5 or g ≥ 7. Using f(m) + 1 ≤ 2^m, the other Φ-terms total at most 2^{⌊n/3⌋} + 2^{⌊n/5⌋} + (n−6)(2^{⌊n/7⌋} − 1) − 2, which is less than 2^{n/2−1} (`key_ineq`).
- **4 ≤ n ≤ 9.** These cases use the values of f from the recursion f(m) = 2^m − 1 − Σ_{g=2}^{m} f(⌊m/g⌋) (`f_rec`). They match the article's Table 1.
- **3.3.** The complements satisfy 2^n − 1 − D(n) = Σ_{g ∤ n} f(⌊n/g⌋) and 2^n − 1 − Φ(n) = Σ_{gcd(g,n) ≠ 1} f(⌊n/g⌋). The term g = 2, which is at least 2^{⌊n/2⌋−1}, lies in the second sum for even n and in the first for odd n. All other terms have g ≥ 3 and total at most n·2^{⌊n/3⌋}.

## INTEGERS 20 A78: Keith's conjectures on partitions with short profile steps

We write P_N for the article's P^{3,3;N}_{D,F}. A partition is 3-distinct if every nonzero part occurs fewer than 3 times, and 3-flat if consecutive parts differ by less than 3, "including the final positive difference", so the smallest part is 1 or 2. Let P_N(q) be the generating function of the 3-distinct, 3-flat partitions with largest part at most N. The article proves (Theorem 1) that (1+q+q²) ∣ P_{3k+1}, (1+q+q²)² ∣ P_{3k+2} and P_{3k} ≡ (−2)^k (mod 1+q+q²), and states two conjectures in §4:

> Conjecture 1. The divisibilities in Theorem 1 are strict, and in fact P_{3k} ≡ (−2)^{k−1}(3(1−q³)·C(k+1,2) − 2) (mod (1+q+q²)²), P_{3k+1} ≡ (1+q+q²) Σ_{j=0}^{k} (3j+1)(−2)^j (mod (1+q+q²)²).
>
> Conjecture 2. We have (1+q³+q⁶) ∥ P_N(q) if and only if N ≡ 7 (mod 9), and for any k ≥ 0, P_{3k}(q) ≡ P_{3k+3}(q) ≡ P_{3k+6}(q) (mod (1+q³+q⁶)).

"Strict" covers all three divisibilities of Theorem 1; the third one, (1+q+q²)² ∤ P_{3k} − (−2)^k, needs k ≥ 1 because P_0 − 1 = 0. Here P_N counts partitions with largest part *at most* N, as in Theorem 1 and the article's recurrence. The value 110771 · 2⁹ quoted in §3.1 of the article counts partitions with largest part exactly 18.

A partition with parts in {1, …, N} is encoded by its multiplicities `m : Fin N → Fin 3` (`m i` copies of the part i + 1). It is 3-flat iff every part s ≥ 3 has a part s' with s − 2 ≤ s' < s.

```lean
def INT20A78.Flat {N : ℕ} (m : Fin N → Fin 3) : Prop :=
  ∀ i : Fin N, m i ≠ 0 → 2 ≤ (i : ℕ) → ∃ j : Fin N, m j ≠ 0 ∧ (i : ℕ) ≤ j + 2 ∧ (j : ℕ) < i
def INT20A78.weight {N : ℕ} (m : Fin N → Fin 3) : ℕ := ∑ i : Fin N, ((i : ℕ) + 1) * (m i : ℕ)
noncomputable def INT20A78.gf (N : ℕ) : ℤ[X] := ∑ m ∈ univ.filter (@Flat N), X ^ weight m

theorem INT20A78.keith_theorem1 (k : ℕ) :
    (1 + X + X ^ 2 : ℤ[X]) ∣ gf (3 * k + 1) ∧ (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k + 2) ∧
      (1 + X + X ^ 2 : ℤ[X]) ∣ gf (3 * k) - C ((-2) ^ k)
theorem INT20A78.keith_conjecture1_three_mul (k : ℕ) (hk : 1 ≤ k) :
    (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣
      gf (3 * k) - C ((-2) ^ (k - 1)) * (C (3 * ((k + 1).choose 2 : ℤ)) * (1 - X ^ 3) - 2)
theorem INT20A78.keith_conjecture1_three_mul_add_one (k : ℕ) :
    (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k + 1) -
      (1 + X + X ^ 2) * C (∑ j ∈ Finset.range (k + 1), (3 * j + 1 : ℤ) * (-2) ^ j)
theorem INT20A78.keith_conjecture1_strict (k : ℕ) :
    ¬ (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k + 1) ∧ ¬ (1 + X + X ^ 2 : ℤ[X]) ^ 3 ∣ gf (3 * k + 2)
theorem INT20A78.keith_conjecture1_strict_three_mul (k : ℕ) (hk : 1 ≤ k) :
    ¬ (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k) - C ((-2) ^ k)
theorem INT20A78.keith_conjecture2_first (N : ℕ) :
    ((1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf N ∧ ¬ (1 + X ^ 3 + X ^ 6 : ℤ[X]) ^ 2 ∣ gf N) ↔ N % 9 = 7
theorem INT20A78.keith_conjecture2_second_false :
    ¬ ∀ k : ℕ, (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k) - gf (3 * k + 3) ∧
      (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k + 3) - gf (3 * k + 6)
theorem INT20A78.keith_conjecture2_corrected (j : ℕ) :
    (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (9 * j) - gf (9 * j + 3) ∧
      (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (9 * j + 3) - gf (9 * j + 6)
theorem INT20A78.keith_conjecture2_second_iff (k : ℕ) :
    ((1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k) - gf (3 * k + 3) ∧
      (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k + 3) - gf (3 * k + 6)) ↔ 3 ∣ k
```

The second sentence of Conjecture 2 fails at k = 1: P_3 ≡ P_6 ≡ 1 but P_9 ≡ 7 + 9q − 9q² + 18q⁴ + 9q⁵ (mod 1+q³+q⁶). `keith_conjecture2_second_iff` (in `Proofs/INT_20_A78/Full.lean`) settles every k: the congruences hold exactly when 3 ∣ k. The direction 3 ∣ k ⇒ congruences is `keith_conjecture2_corrected`. For the converse, the only obstruction is the difference P_{9j+9} − P_{9j} (P_{9j} ≡ P_{9j+3} ≡ P_{9j+6} by `corrected_period`), and the Lean proof shows its image under the 𝔽₂ companion-matrix evaluation `Mod2.ev` is nonzero for every j: the state recursion `Mod2.st` is periodic with period 252, which reduces the claim to the finite range 1 ≤ j ≤ 29, checked by `decide +kernel` (30 chunk lemmas), plus j = 0. The file sets `maxHeartbeats 1600000`. (A paper proof via the 9-step transfer matrix, the recursion G_{j+2} = τG_{j+1} + 2G_j and the field 𝔽₂[q]/(1+q³+q⁶) is in the note.)

**How the proof works.** Write Φ₃ = 1+q+q², Φ₉ = 1+q³+q⁶, A_N = 1+q^N+q^{2N} and B_N = q^N+q^{2N}.
- `Comb.lean` proves `gf N = P N`, where P is defined by the article's recurrence P_N = A_N P_{N−1} − B_N P_{N−3}, by splitting off the multiplicity of the largest part.
- **Conjecture 1.** In ℤ[q]/(Φ₃²), q³ = 1 + d with d = (q−1)Φ₃ and d² = 0, so q^{3m} = 1 + m·d. An induction on k over the three residues of N mod 3 gives both formulas. Strictness: P_{3k+1} ≡ S_k Φ₃ (mod Φ₃²) with S_k odd, and P_{3k} − (−2)^k ≡ −(−2)^{k−1} T_k (q−1) Φ₃ (mod Φ₃²) with T_k = 3·C(k+1,2) ≠ 0. Modulo Φ₃³, P_{3k+2} ≡ γ_k q Φ₃² with γ_0 = −2 and γ_k = γ_{k−1} − (3k+2) S_k. The closed form 18γ_k = 2(−36k²−72k−28)(−2)^k + 9k² + 21k + 20 shows γ_k ≠ 0.
- **Conjecture 2, divisibility.** In ℤ[q]/(Φ₉), q⁹ = 1. For N ≡ 3, 6 (mod 9), A_N ≡ 0 and B_N ≡ −1, so P_{9j} ≡ P_{9j+3} ≡ P_{9j+6}; this is also the corrected second sentence. Eliminating P_{9j+1} and P_{9j+4} gives P_{9j+7} ≡ λ P_{9j} − B₇B₄B₁ P_{9j−2} with λ = A₇ − B₇A₄ + B₇B₄A₁ ≡ 0, and induction on j gives Φ₉ ∣ P_{9j+7}.
- **Conjecture 2, non-divisibility.** Polynomials are evaluated at the companion matrix of Φ₉ over 𝔽₂, a ring map that kills Φ₉. The images of P_N and of its derivative P_N′ follow a finite-state recursion, which becomes periodic with period 252 from N = 18 on. The kernel runs 272 steps of the recursion (`decide +kernel` on 8-step chunks). It finds P_N ≢ 0 for N ≢ 7 (mod 9) and P_N′ ≢ 0 for N ≡ 7 (mod 9). If Φ₉² ∣ P_N then Φ₉ ∣ P_N′, so the second fact gives Φ₉² ∤ P_N. The same computation shows Φ₉ ∤ P_6 − P_9.
- `scripts/int_20_a78/gen_mod2.py` regenerates the chunk lemmas of `Mod2.lean`, and `gen_phi3.py` computes the `linear_combination` coefficients used in `Phi3.lean`.

### Every multiplicity bound m

`Proofs/Keith3Adic.lean` replaces 3 by any m ≥ 1 in the multiplicity condition (every part occurs fewer than m times; the flatness condition stays "differences less than 3"). Let P^{(m)}_N be defined by Keith's recurrence P_N = A_N P_{N−1} − B_N P_{N−3} with A_N = Σ_{a<m} q^{aN}, B_N = A_N − 1 and the initial values P_0 = 1, P_1 = A_1, P_2 = A_1A_2. For m = 3 this is the P_N above. Let Φ_{3^j} = 1 + q^{3^{j−1}} + q^{2·3^{j−1}}. We prove, for every m ≥ 1:
- if 3^j ∣ m with j ≥ 1, then Φ_{3^j} ∣ P^{(m)}_N exactly when 3 ∤ N, and P^{(m)}_{3k} ≡ (1 − m)^{⌊k/3^{j−1}⌋} (mod Φ_{3^j}). For m = 3, j = 1 this is Keith's Theorem 1;
- the three-step period P_{3k} ≡ P_{3k+3} ≡ P_{3k+6} (mod Φ_9) holds for every k exactly when m ≡ 1 (mod 9), and then P^{(m)}_N ≡ 1 (mod Φ_9) for all N;
- if 3 ∣ m, the period holds at k exactly when 3 ∣ k. For m = 3 this is the corrected second sentence of Conjecture 2;
- if m ≡ 2 (mod 3), the period fails for every k.

```lean
noncomputable def Keith3Adic.Phi (j : ℕ) : ℤ[X] := 1 + X ^ (3 ^ (j - 1)) + X ^ (2 * 3 ^ (j - 1))
noncomputable def Keith3Adic.A (m N : ℕ) : ℤ[X] := ∑ a ∈ Finset.range m, X ^ (a * N)
noncomputable def Keith3Adic.B (m N : ℕ) : ℤ[X] := A m N - 1
noncomputable def Keith3Adic.Pm (m : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => A m 1
  | 2 => A m 1 * A m 2
  | n + 3 => A m (n + 3) * Pm m (n + 2) - B m (n + 3) * Pm m n
-- π j : ℤ[X] →+* ℤ[X] ⧸ Ideal.span {Phi j}

theorem Keith3Adic.A1 (m j N : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) :
    (Phi j ∣ Pm m N) ↔ ¬ 3 ∣ N
theorem Keith3Adic.formula4 (m j k : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) :
    Phi j ∣ Pm m (3 * k) - C ((1 - (m : ℤ)) ^ (k / 3 ^ (j - 1)))
theorem Keith3Adic.B_iff (m : ℕ) (hm0 : 1 ≤ m) :
    (∀ k : ℕ, π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
      π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6))) ↔ m % 9 = 1
theorem Keith3Adic.Bplus_i (m : ℕ) (hm0 : 1 ≤ m) (hm : 3 ∣ m) (k : ℕ) :
    (π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
      π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6))) ↔ 3 ∣ k
theorem Keith3Adic.Bplus_ii (m : ℕ) (hm0 : 1 ≤ m) (hm : m % 3 = 2) (k : ℕ) :
    ¬ (π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
        π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6)))
```

`Pm` is defined by the recurrence. That it is the generating function of the partitions described above is the same splitting of the largest part as in `Comb.lean`; for m ≠ 3 this step is not formalized. For m ≡ 4, 7 (mod 9) we only checked numerically that the period fails for every k, so it is not stated here.

**How the proof works.** Work in ℤ[q]/(Φ_{3^j}), where q^{3^j} = 1. If 3^j ∣ m, then A_N = 0 and B_N = −1 when 3^j ∤ N, and A_N = m, B_N = m − 1 when 3^j ∣ N. The recurrence then gives P_{3k+1} ≡ P_{3k+2} ≡ 0, and P_{3k} is multiplied by 1 − m each time k reaches a positive multiple of 3^{j−1}. Modulo Φ_9: if m ≡ 1 (mod 9) then A_N ≡ 1 for 9 ∤ N, and induction gives P_N ≡ 1. Otherwise A_N for 9 ∤ N depends only on m mod 9, and the failure of the period is certified by evaluating at q = 2 and reducing modulo Φ_9(2) = 73. The statements for 3 ∣ m and m ≡ 2 (mod 3) also use P_N(1) modulo 3, which satisfies a three-term recurrence.

## EJC 28(3) P3.12: state complexity of mX+r for digit-counting sets

For a base b ≥ 2, a digit c, M ≥ 2 and R < M, let X_{b,c,M,R} = {n : |rep_b(n)|_c ≡ R (mod M)}. The state complexity sc_b(Y) of a set Y is the number of left quotients of the language 0* rep_b(Y), which is the number of states of its minimal complete DFA. Charlier, Cisternino and Massuir (Electron. J. Combin. 28(3) (2021) #P3.12, arXiv:1910.08543, §10; also §3.9 of Massuir's 2021 thesis) proved that sc_{2^p}(m𝒯 + r) = 2k + ⌈z/p⌉ for the Thue–Morse set 𝒯 = X_{2,1,2,0}, and wrote:

> More precisely, we conjecture that whenever the base b is a prime power, i.e. b = q^p for some prime q, then the state complexity of mX_{b,c,M,R} + r is given by the formula Mk + ⌈z/p⌉ where k is the part of the multiple m that is prime to the base b, i.e. m = kq^z with gcd(k, q) = 1.

Here c is any digit of A_b, m ≥ 1 and 0 ≤ r < m. We prove that **for every base b, every nonzero digit c and m = k·b^z with gcd(k, b) = 1, sc_b(mX_{b,c,M,R} + r) = Mk + z for all r < m**. This gives the conjecture for every prime base and nonzero digit, and for prime-power bases q^p when p ∣ z. The formula fails for c = 0, and for the base 4 with m = 2.

```lean
def EJC28P12.val (b : ℕ) (w : List (Fin b)) : ℕ := w.foldl (fun a d => a * b + d) 0
def EJC28P12.X (b c M R : ℕ) : Set ℕ := {n | (Nat.digits b n).count c % M = R}
def EJC28P12.L (b c M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ X b c M R, val b w = m * n + r}
noncomputable def EJC28P12.sc {b : ℕ} (L : Set (List (Fin b))) : ℕ :=
  Nat.card (Set.range fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ L})

theorem EJC28P12.sc_eq (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (L b c M R (k * b ^ z) r) = M * k + z
theorem EJC28P12.conjecture_prime_base (q c M R m r : ℕ) (hq : q.Prime) (hc0 : 0 < c)
    (hcq : c < q) (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m) :
    sc (L q c M R m r) = M * (m / q ^ (m.factorization q)) + m.factorization q
theorem EJC28P12.conjecture_prime_power_of_dvd (q p c M R k z r : ℕ) (hq : q.Prime)
    (hp : 0 < p) (hpz : p ∣ z) (hc0 : 0 < c) (hcb : c < q ^ p) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q ^ z) :
    sc (L (q ^ p) c M R (k * q ^ z) r) = M * k + (z + p - 1) / p
theorem EJC28P12.counterexample_zero_digit : sc (L 2 0 2 0 1 0) ≠ 2 * 1 + 0
theorem EJC28P12.counterexample_prime_power : sc (L 4 1 2 0 2 0) ≠ 2 * 1 + 1
```

`Nat.card` of an infinite set is 0, so the equalities also show that the set of quotients is finite. The exact values in the two counterexamples are 3 (now a special case of `sc_X_zero_digit` below, with b = 2, M = 2, R = 0) and 4 (a special case of `M3` below, with q = 2, c = 1, M = 2, R = 0, k = 1, r = 0). For c = 0 the subsections on the zero digit below give the exact increment when m is multiplied by b, and a closed formula for every m = k·b^z with gcd(k, b) = 1, in particular for powers of the base, and for m = k·b^j with gcd(k, b) > 1 and B_b(k) ∣ b. The case b = q^p with p ∤ z is settled in the next subsection; there the value can depend on r (b = 4, c = 1, M = 2, R = 0, m = 6 gives 8 or 9).

### Prime-power bases with p ∤ z

`Proofs/EJC_28_3_P12_Long.lean` states four further theorems. The proofs are in `EJC_28_3_P12_Long_M2.lean` and `EJC_28_3_P12_Long_M5a.lean` to `EJC_28_3_P12_Long_M5g.lean`, and the shared definitions are in `EJC_28_3_P12_Long_Defs.lean`. Here q ≥ 2 need not be prime.

- **M2 (multiplying m by the base).** For every base b, c ≠ 0, r < m and digit d₀ < b, sc_b(mb·X + (br + d₀)) = sc_b(mX + r) + 1.
- **M5_reduce.** For b = q^p and m = k·q^v with gcd(k, q) = 1, sc_b(mX + r) = sc_b(k·q^{v mod p}·X + ⌊r / b^{⌊v/p⌋}⌋) + ⌊v/p⌋. This reduces every m of this form to the exponent v mod p.
- **M5.** Let b = q^p, 1 ≤ s < p, m = k·q^s with gcd(k, q) = 1, Q = q^{p−s} and c₀ = c mod Q. Let J_Q(0) = {1}, J_Q(c₀) = {c₀, c₀+1} ∩ [1, Q−1] for c₀ ≥ 1, and D = {⌊jk/Q⌋ : j ∈ J_Q(c₀)}. Then sc_b(mX + r) = M(k + |D|) + ε. Write r = αk + β with β < k. If q^s = 2, then ε = 0 exactly when β ∈ D. If q^s ≥ 3, then ε = 0 exactly when β ∈ D and α = ⌊c/Q⌋.
- **M3** is M5 with p = 2 and s = 1.

Since |D| ≥ 1 and M ≥ 2, the value in M5 is at least Mk + 2. The conjectured value is Mk + ⌈z/p⌉ = Mk + 1, so the conjecture fails for every such m. With M5_reduce this gives sc for every nonzero digit and every m = k·q^z with gcd(k, q) = 1 in a base q^p.

```lean
def EJC28P12.J (Q c0 : ℕ) : Finset ℕ :=
  if c0 = 0 then {1} else {c0, c0 + 1} ∩ Finset.Icc 1 (Q - 1)
def EJC28P12.D (Q k c0 : ℕ) : Finset ℕ :=
  (J Q c0).image (fun j => j * k / Q)
def EJC28P12.lowM3 (q k c : ℕ) : Finset ℕ :=
  if q = 2 then (Finset.range (k * q)).filter (fun r => r % k ∈ D q k (c % q))
  else (D q k (c % q)).image (fun β => (c / q) * k + β)
def EJC28P12.lowM5 (q p s k c : ℕ) : Finset ℕ :=
  if q ^ s = 2 then
    (Finset.range (k * q ^ s)).filter (fun r => r % k ∈ D (q ^ (p - s)) k (c % (q ^ (p - s))))
  else (D (q ^ (p - s)) k (c % (q ^ (p - s)))).image
    (fun β => (c / (q ^ (p - s))) * k + β)

theorem EJC28P12.M2 (b c M R m r d0 : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (L b c M R (m * b) (b * r + d0)) = sc (L b c M R m r) + 1
theorem EJC28P12.M3 (q c M R k r : ℕ)
    (hq : 2 ≤ q) (hc0 : 0 < c) (hcb : c < q ^ 2) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q) :
    sc (L (q ^ 2) c M R (k * q) r) =
      M * (k + (D q k (c % q)).card) +
        (if r ∈ lowM3 q k c then 0 else 1)
theorem EJC28P12.M5 (q p s c M R k r : ℕ)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (hs0 : 1 ≤ s) (hsp : s < p)
    (hc0 : 0 < c) (hcb : c < q ^ p) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q ^ s) :
    sc (L (q ^ p) c M R (k * q ^ s) r) =
      M * (k + (D (q ^ (p - s)) k (c % (q ^ (p - s)))).card) +
        (if r ∈ lowM5 q p s k c then 0 else 1)
theorem EJC28P12.M5_reduce (q p v c M R k r : ℕ)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (hc0 : 0 < c) (hcb : c < q ^ p)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hkq : Nat.Coprime k q)
    (hr : r < k * q ^ v) :
    r / ((q ^ p) ^ (v / p)) < k * q ^ (v % p) ∧
      sc (L (q ^ p) c M R (k * q ^ v) r) =
        sc (L (q ^ p) c M R (k * q ^ (v % p))
          (r / ((q ^ p) ^ (v / p)))) + v / p
```

**How the proof works.** Write a prefix of value N as the pair (N mod m, χ(N/m)), where χ counts the digit c modulo M. For M2 this pair is a right congruence, and the left quotients of the new language are those of the old one plus one extra class. For M5 a key of N is built from three things: the residue β = (N mod m) mod k, whether ⌊(N mod m)/k⌋ = ⌊c/Q⌋, and the digit count, adjusted by whether the carry digit ⌊(βb + d)/m⌋ can hit c₀. Two prefixes have the same left quotient exactly when they have the same key (`qT_eq_iff_Kn`). The separating suffixes come from `exists_suffix`; gcd(k, b) = 1 separates different β. The residues β whose carry digit takes the value c₀ and is not constant are exactly the elements of D (`filter_inD_eq_D`). Counting keys layer by layer gives the formula (`card_Kn_closed`).

**How the proof works.** The quotient of a prefix w depends only on n = val w. Let χ(n) = |rep_b(n)|_c mod M; because c ≠ 0, χ(a·b^s + u) ≡ χ(a) + χ(u) for u < b^s.
- A suffix of length ℓ ≥ z is accepted iff a condition on (n mod k, χ(⌊n/k⌋)) holds, since n·b^ℓ + e = m·⌊n/k⌋·b^{ℓ−z} + ((n mod k)·b^ℓ + e).
- A suffix of length ℓ < z can only be accepted if its value is r mod b^ℓ. Let P_ℓ(n) say that this suffix is accepted. If α is the least ℓ < z with P_ℓ(n), every suffix of length ≥ α is decided by α alone.
- So the classes are "least α < z with P_α" (z classes) and otherwise the pair (n mod k, χ(⌊n/k⌋)) (kM classes): at most Mk + z quotients.
- For the lower bound, each class gets a representative, built with a counting argument (fewer than b^s numbers below b^s are excluded). Classes α are separated by the padded last α digits of r. Pairs are separated by a long suffix landing on m·d + r with a prescribed χ(d); gcd(k, b) = 1 forces equal n mod k.

### The zero digit: multiplying m by the base

For c = 0 the multiplication law M2 fails: multiplying m by the base adds 1 or 2 to the state complexity. `Proofs/EJC_28_3_P12_Long_M6a.lean`, `M6b.lean` and `M6c.lean` prove the exact criterion (Theorem `thm:zero`, the zero-digit criterion of the long paper).

Let b ≥ 2, M ≥ 2, 0 ≤ R < M, m ≥ 1, r < m, d₀ < b and r' = br + d₀. Put T = mX + r and T' = mb·X + r', where X = X_{b,0,M,R} and χ(n) is the number of zero digits of rep_b(n) modulo M (rep_b(0) is empty). For a prefix value N let π_m(N) = (N mod m, [N < m], χ(⌊N/m⌋)), and let C_T(N) be the set of triples π_m(N') over all prefix values N' with the same left quotient as N in T. Then δ = sc_b(T') − sc_b(T) is 1 or 2, and for every y₁ ≥ 1 with χ(y₁) = R:

δ = 2 ⟺ R = 0, r' < m, C_T(r') ≠ C_T(r' + mb·y₁) and |C_T(r')| ≥ 2.

`M6_y1` shows that y₁ = b^R qualifies, so the quantifier is not vacuous. |C_T(r')| counts triples, not integers. δ is written as sc T' = sc T + 1 or + 2 to avoid truncated subtraction.

```lean
def EJC28P12.piZ (b M k N : ℕ) : ℕ × Bool × ℕ :=
  (N % k, decide (N < k), chi b 0 M (N / k))
def EJC28P12.clsZ (b M R m r N : ℕ) : Set (ℕ × Bool × ℕ) :=
  {τ | ∃ N', piZ b M m N' = τ ∧ qT b 0 M R m r N' = qT b 0 M R m r N}
theorem EJC28P12.M6_y1 (b M R : ℕ) (hb : 2 ≤ b) (hR : R < M) :
    0 < b ^ R ∧ chi b 0 M (b ^ R) = R
theorem EJC28P12.M6 (b M R m r d0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    (sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 ∨
      sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2) ∧
    ∀ y1 : ℕ, 0 < y1 → chi b 0 M y1 = R →
      (sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2 ↔
        R = 0 ∧ b * r + d0 < m ∧
        clsZ b M R m r (b * r + d0) ≠ clsZ b M R m r (b * r + d0 + m * b * y1) ∧
        2 ≤ Nat.card (clsZ b M R m r (b * r + d0)))
```

`qT b 0 M R m r N` is the left quotient of T at prefix value N, and `L`, `sc` and `chi` are the definitions used for M2.

**How the proof works.** The triple π_m(N) determines the left quotient of N in T, and π_m(N) lies in C_T(N), so every class C_T(N) is a nonempty set of triples. The left quotients of T' at N are the pairs (quotient of T at N, whether N ∈ T'). So δ is the number of T-classes that are split, that is, contain both members and nonmembers of T'. Every member of T' has the triple of r' + mb·y₁, except r' itself when R = 0 and r' < m. The class of r' + mb·y₁ is always split: a nonmember with the same triple exists (`exists_witness`). So δ ∈ {1, 2}, and δ = 2 exactly when the class of r' is a second class that is also split. Suppose R = 0, r' < m and C_T(r') ≠ C_T(r' + mb·y₁). If |C_T(r')| = 1, every prefix value in that class has the triple (r', 1, 0), so it equals r' (`eq_of_card_clsZ_one`), and r' is a member. If |C_T(r')| ≥ 2, the class contains a prefix value N₁ with π_m(N₁) ≠ π_m(r'); N₁ is not r' and is not in the class of r' + mb·y₁, so it is a nonmember (`mem_cls_cases`).

### The zero digit at m = b^j: a closed formula

For m = b^j the criterion above becomes a closed formula. `Proofs/EJC_28_3_P12_Long_M7a.lean` proves the case j = 0, `Proofs/EJC_28_3_P12_Long_M7b.lean` proves Theorem A, and `Proofs/EJC_28_3_P12_Long_M7.lean` states the three theorems and proves Theorem B by induction on j. Let len_b(n) be `(Nat.digits b n).length`. Throughout, b ≥ 2 and M ≥ 2; Theorem A fixes R = 0, and the other two theorems assume R < M.

- `sc_X_zero_digit` (the case j = 0): sc_b(X_{b,0,M,R}) = M + 1.
- Theorem A (`delta_pow`): for R = 0, m = b^j with j ≥ 1, r < b^j, d₀ < b and br + d₀ < b^j, one multiplication by b adds 2 when 0 < br + d₀ and (j − len_b(br + d₀)) % M ≠ M − 1, and adds 1 otherwise.
- Theorem B (`sc_pow_zero_digit`): sc_b(b^j X_{b,0,M,R} + r) = M + 1 + j + [R = 0]·len_b(r)·[M ∤ (j − len_b(r))], for r < b^j, written with an `if` in Lean. The extra term is 0 when R ≠ 0, when r = 0, and when M ∣ (j − len_b(r)).

```lean
theorem EJC28P12.sc_X_zero_digit (b M R : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) :
    sc (L b 0 M R 1 0) = M + 1
theorem EJC28P12.delta_pow (b M j r d0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hj : 0 < j)
    (hr : r < b ^ j) (hd0 : d0 < b) (hrp : b * r + d0 < b ^ j) :
    sc (L b 0 M 0 (b ^ j * b) (b * r + d0)) =
      sc (L b 0 M 0 (b ^ j) r) +
        (if 0 < b * r + d0 ∧ (j - (Nat.digits b (b * r + d0)).length) % M ≠ M - 1
          then 2 else 1)
theorem EJC28P12.sc_pow_zero_digit (b M R j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hr : r < b ^ j) :
    sc (L b 0 M R (b ^ j) r) =
      M + 1 + j +
        (if R = 0 ∧ ¬ M ∣ (j - (Nat.digits b r).length)
          then (Nat.digits b r).length else 0)
```

The truncated subtraction `j - len_b(...)` does not truncate under the hypotheses: len_b(n) ≤ j when n < b^j. Theorem `thm:zero` of the long paper is the general criterion `EJC28P12.M6` above; this subsection specializes it to m = b^j.

**How the proof works.** For j = 0, the left quotient at a prefix value N ≥ 1 is determined by the zero count of N modulo M, giving at most M quotients there plus the quotient at 0; the M + 1 prefix values 0, 1, b, …, b^{M−1} are pairwise separated (by a suffix 0^k for a suitable k, and by 0^k·1 for a suitable k against the quotient at 0). For Theorem A the criterion of thm:zero is evaluated on the power family: with y₁ = 1 (so χ(y₁) = 0 = R), when 1 ≤ r' < m, the class of r' = br + d₀ equals the class of r' + mb exactly when 1 + j − len_b(r') ≡ 0 (mod M), and the class of r' contains at least two triples; when r' = 0, the class of r' contains only one triple, so the increment is 1. Theorem B follows by induction on j along the chain r_0 = 0, r_i = b·r_{i−1} + d_i, where d_1⋯d_j is the j-digit zero-padded expansion of r: the base case is j = 0, a step adds 1 by `M6` when R ≠ 0 or r_i ≥ b^{i−1}, adds 1 when r_i = 0 by the singleton-class argument, and is given by Theorem A when R = 0 and 1 ≤ r_i < b^{i−1}. If R = 0, r ≥ 1 and p is the position of the first nonzero digit, the steps adding 2 are exactly i = p, …, j when p ≥ 2 and M ∤ (p − 1), and j − p + 1 = len_b(r), p − 1 = j − len_b(r).

### The zero digit at m = k·b^j with gcd(k, b) = 1

Write m = k·b^j, where b^j is the largest power of b dividing m, so that b ∤ k. When moreover gcd(k, b) = 1 (automatic when b is prime, a real restriction otherwise), the criterion above becomes a closed formula for c = 0, of which `sc_pow_zero_digit` is the case k = 1. `Proofs/EJC_28_3_P12_GenM_Defs.lean` fixes the definitions and `Proofs/EJC_28_3_P12_GenM_Main.lean` proves the formula. Throughout, b ≥ 2, M ≥ 2, 0 ≤ R < M, k ≥ 1, gcd(k, b) = 1, r < k·b^j, and len_b(n) = `(Nat.digits b n).length`.

For s ≥ 1, e_k(s) is the unique integer with k·b^{e_k(s)−1} ≤ s < k·b^{e_k(s)}; it is positive when s ≥ k and at most 0 when 1 ≤ s < k. A nonzero proper prefix of k is a number ⌊k/b^t⌋ with 1 ≤ t < len_b(k). Equivalently, 1 ≤ s < k is a nonzero proper prefix exactly when (s+1)·b^{t_0} > k, where t_0 = −e_k(s) ≥ 0. This equivalence needs gcd(k, b) = 1 (for b = 2, k = 2, s = 1 the two descriptions differ), and the proof uses gcd(k, b) = 1 in other places as well. Put s_d = ⌊r/b^d⌋, put d_min = j when R ≠ 0 and d_min = 0 when R = 0, and let Φ_R(d, s) be the condition (d − j) + e_k(s) ≡ R (mod M) when R ≠ 0, and j − d − e_k(s) ≢ 0 (mod M) when R = 0.

- `sc_general_zero_digit` (theorem G): sc_b((k·b^j)X_{b,0,M,R} + r) = kM + len_b(m) + #{d : d_min ≤ d ≤ len_b(m) − 1, s_d ≥ 1, s_d is not a nonzero proper prefix of k, Φ_R(d, s_d)}.

The extra term is `extraG b M R k j r`, and the range d ≤ len_b(m) − 1 is `d < lm` with `lm = (Nat.digits b (k * b ^ j)).length`.

```lean
def EJC28P12.eK (b k s : ℕ) : ℤ :=
  if s = 0 then 0
  else if k ≤ s then (eKHigh b k s : ℤ)
  else -(eKLow b k s : ℤ)
def EJC28P12.isProperPrefix (b k s : ℕ) : Bool :=
  decide (1 ≤ s) && decide (s < k) &&
    decide (k < (s + 1) * b ^ eKLow b k s)
def EJC28P12.phiCondG (b M R k j d s : ℕ) : Bool :=
  if R = 0 then
    decide (((j : ℤ) - (d : ℤ) - eK b k s) % (M : ℤ) ≠ 0)
  else
    decide (((d : ℤ) - (j : ℤ) + eK b k s) % (M : ℤ) = (R : ℤ))
def EJC28P12.extraG (b M R k j r : ℕ) : ℕ :=
  let lm := (Nat.digits b (k * b ^ j)).length
  let dmin := if R = 0 then 0 else j
  ((List.range lm).filter (fun d =>
    decide (dmin ≤ d) &&
    decide (1 ≤ r / b ^ d) &&
    (!isProperPrefix b k (r / b ^ d)) &&
    phiCondG b M R k j d (r / b ^ d))).length
theorem EJC28P12.sc_general_zero_digit (b M R k j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (hr : r < k * b ^ j) :
    sc (L b 0 M R (k * b ^ j) r) =
      k * M + (Nat.digits b (k * b ^ j)).length + extraG b M R k j r
```

The 11 modules split the proof as follows. `Defs` fixes the four definitions above. `Bridge` proves the arithmetic part: the specification of `eK`, the equivalence of the two characterizations of nonzero proper prefixes, the aligned block lemma and the reachability lemma. `BpBridge` exposes the `bp_`-prefixed interface and proves the four lemmas that `Bridge` does not cover. `Recur` proves how `extraG` changes when j grows by one. `G2Aux` and `G2Aux2` supply the base-block ingredients: membership formulas for main and transient triples, hit intervals, the aligned block inside a hit interval, and the separating suffixes. `Base1` proves that the kM main triples give kM distinct quotients, and `G4Aux` proves that the failed transients are counted by L + E0. `Base2` assembles the base block, `Chain` proves the multiply-by-base steps, and `Main` assembles theorem G by induction on j.

For k = 1 the formula reduces to `sc_pow_zero_digit` of the previous subsection: len_b(1) = 1, the interval [1, k − 1] is empty, there is no nonzero proper prefix, and e_1(s) = len_b(s). The case gcd(k, b) > 1 is not covered by theorem G; the next subsection handles the subcase B_b(k) ∣ b. The base term itself fails there: for b = 4, M = 2, R = 0, m = 6 (k = 6) and r = 0 the exact value is 10, while kM + len_b(m) is 14.

**How the proof works.** For j = 0 the modulus is m = k and the remainder is a0 = r < k; write T(k, a0) = k·X_{b,0,M,R} + a0. The triple of a prefix value N is π_k(N) = (N mod k, [N < k], χ(⌊N/k⌋)); the reachable triples are the kM main triples (res, False, x) and the k transient triples (res, True, 0). The kM main triples are pairwise separated (`bp_main_qT_injective`): b^ℓ is invertible modulo k, so one suffix separates two different residues, and the aligned block lemma produces, inside any long enough interval, a block in which the zero count takes M consecutive values, which separates different x. A transient either merges with a main triple of the same residue (`b2_merge`) or fails, and a failed transient forms a class of its own (`b2_fail_singleton`). The failed residues are 0, the L − 1 nonzero proper prefixes of k (L = len_b(k)), and the residues ⌊a0/b^ℓ⌋ that are blocked at a short layer ℓ; distinct blocking layers give distinct residues, so there are L + E0 failed transients, where E0 = `extraG b M R k 0 a0` counts the blocking layers (`G4_fail_card`). Hence sc(T(k, a0)) = kM + L + E0 (`bp_base_sc`). For j ≥ 1 the proof multiplies the modulus by b one step at a time and uses `M6`. When R ≠ 0 every step adds 1 (`bp_sc_step_ne`) and `extraG` does not change (`bp_extraG_succ_ne`). When R = 0 the step from k·b^j to k·b^{j+1}, with new remainder r and previous remainder ⌊r/b⌋, adds 2 exactly when r ≥ 1, r is not a nonzero proper prefix of k, and (j + 1) − e_k(r) ≢ 0 (mod M) (`bp_sc_step_zero`); this is the new d = 0 term of `extraG` (`bp_extraG_succ_zero`). Behind `bp_sc_step_zero` is a case analysis on r with m0 = k·b^j: r ≥ m0 gives 1 by `M6`; r = 0 gives 1 because its class is a singleton (`bp_not_two_le_card_clsZ_zero_genm`); a nonzero proper prefix gives 1 for the same reason (`bp_not_two_le_card_clsZ_properPrefix_genm`); otherwise r has a tier s with (r + 1)·b^s ≤ m0 ≤ r·b^{s+1}, its class contains at least two triples (`bp_two_le_card_clsZ_tier_genm`), it equals the class of r + m0·b exactly when s ≡ M − 1 (mod M) (`bp_qT_eq_iff_tier_genm`), and s = j − e_k(r) (`bp_tier_eq`).

### The zero digit at m = k·b^j with gcd(k, b) > 1 and B_b(k) ∣ b

Write m = k·b^j with b ∤ k, as in the previous subsection. Theorem G covers gcd(k, b) = 1. This subsection covers gcd(k, b) > 1 under the extra condition B_b(k) ∣ b, where B_b(k) = ∏_{p ∣ b} p^{v_p(k)} is the b-part of k. For example b = 4, k = 6 gives B_4(6) = 2, which divides 4. `Proofs/EJC_28_3_P12_NcA_Defs.lean` fixes the definitions and `Proofs/EJC_28_3_P12_NcA_Main.lean` proves the formula. Throughout, b ≥ 2, M ≥ 2, 0 ≤ R < M, k ≥ 1, b ∤ k, gcd(k, b) > 1, B_b(k) ∣ b and r < k·b^j.

Put B = B_b(k), K0 = k / B, L = len_b(k), a0 = ⌊r / b^j⌋ and c = ⌊k / b⌋. For κ ≥ 2 and 1 ≤ res < κ, as in the previous subsection, res has tier s at κ when (res + 1)·b^s ≤ κ ≤ res·b^{s+1}; the tier is unique when it exists (`stairH b res κ`). For 0 ≤ rr < k let E_R(rr) be the number of layers ℓ in [0, L − 2] such that res_ℓ = ⌊rr / b^ℓ⌋ ≥ 1, res_ℓ has a tier s at k, and ℓ − s ≢ 0 (mod M) when R = 0, or ℓ − s − R ≡ 0 (mod M) when R ≠ 0 (`eCountH`). Write [P] = 1 if P holds and 0 otherwise. The base value baseH(a0) is

- M(K0 + 1) + 2 − [a0 = 0] − [B = 2 and 2·a0 = k] when L = 1;
- M(K0 + 1) + L + E_0(a0) when L ≥ 2 and R = 0;
- M(K0 + 1) + L + E_R(a0) − [a0 ∈ Spec] when L ≥ 2 and R ≠ 0, where Spec contains c, also c + K0 when B = 2 and c + K0 < k, and also a0 itself when E_R(a0) ≥ 1.

For 1 ≤ i ≤ j put r_i = ⌊r / b^{j−i}⌋ and m0 = k·b^{i−1}. Then ε_i = 1 when 0 < r_i < m0 and either r_i has a tier s at m0 with s ≢ M − 1 (mod M), or r_i = c; otherwise ε_i = 0.

- `sc_nc_aligned_zero_digit` (theorem H): sc_b((k·b^j)X_{b,0,M,R} + r) = baseH(a0) + j when R ≠ 0, and baseH(a0) + j + ε_1 + … + ε_j when R = 0.

In Lean the right-hand side is `scH b M R k j r`, and ε_i is `epsH b M k j r i`.

```lean
def EJC28P12.bPart (b k : ℕ) : ℕ :=
  (bPartLoop b 2 k 1 (b + 1)).2
def EJC28P12.stairH (b res kk : ℕ) : Option ℕ :=
  if res = 0 ∨ kk ≤ res then none else stairAux b res kk 0 1 kk
def EJC28P12.eCountH (b M R k rr : ℕ) : ℕ :=
  let L := (Nat.digits b k).length
  ((List.range (L - 1)).filter (fun ell : ℕ =>
    let res := rr / b ^ ell
    decide (res ≠ 0) &&
      (match stairH b res k with
       | none => false
       | some s =>
           if R = 0 then decide (((ell : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0)
           else decide (((ell : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)))).length
def EJC28P12.baseH (b M R k a0 : ℕ) : ℕ :=
  let B := bPart b k
  let K0 := k / B
  let L := (Nat.digits b k).length
  if L = 1 then
    M * (K0 + 1) + 2 - (if a0 = 0 then 1 else 0) -
      (if B = 2 ∧ 2 * a0 = k then 1 else 0)
  else
    let e := eCountH b M R k a0
    let val := M * (K0 + 1) + L + e
    if R = 0 then val
    else
      val - (if (decide (a0 = k / b) ||
                  (decide (B = 2) && decide (k / b + K0 < k) &&
                    decide (a0 = k / b + K0)) ||
                  decide (1 ≤ e)) then 1 else 0)
def EJC28P12.epsH (b M k j r i : ℕ) : ℕ :=
  let ri := r / b ^ (j - i)
  let m0 := k * b ^ (i - 1)
  if (decide (0 < ri) && decide (ri < m0) &&
        ((match stairH b ri m0 with
          | some s => decide (s % M ≠ M - 1)
          | none => false) ||
          decide (ri = k / b))) then 1 else 0
def EJC28P12.scH (b M R k j r : ℕ) : ℕ :=
  let a0 := r / b ^ j
  let chain :=
    if R = 0 then
      (List.range j).foldl (fun acc t => acc + epsH b M k j r (t + 1)) 0
    else 0
  baseH b M R k a0 + j + chain
theorem EJC28P12.sc_nc_aligned_zero_digit (b M R k j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b)
    (hB : bPart b k ∣ b) (hr : r < k * b ^ j) :
    sc (L b 0 M R (k * b ^ j) r) = scH b M R k j r
```

`bPartLoop` and `stairAux` are fuel-bounded loops; `Bridge` proves that `bPart b k` is the b-part of k and that `stairH` returns the tier.

The 11 modules split the proof as follows. `Defs` fixes the definitions. `Bridge` proves the specifications of `bPart` and `stairH`, rewrites `eCountH`, `epsH` and `scH` as counts and sums, and shows that the subtractions in `baseH` do not truncate. `Layers` proves the tier arithmetic: uniqueness of tiers, tiers at a modulus k·b^h, and the layer structure that B ∣ b gives. `BpBridge` exposes an `nc_`-prefixed interface to existing lemmas and adds the arithmetic of the base block: the `padz` function, the layer sets I_β, and the tier inequalities. `Recur` proves how `scH` changes when j grows by one. `Base1` proves reachability, the window criterion for main triples and the main class count. `F2Aux` and `F2Aux2` prove the transient part of the base block: when a transient merges with a main triple, which transients fail, how many fail, and the assembled base formula. `Base2` states these results under their `nc_` names (`nc_fail_set_iff`, `nc_fail_card`, `nc_base_sc`), together with the L = 1 counts (`nc_main_count_L1`, `nc_fail_L1`). `Chain` proves the multiply-by-base steps, and `Main` assembles theorem H by induction on j.

For b = 4, M = 2, R = 0 and m = 6 (k = 6, j = 0) theorem H gives 10 for every r < 6, the value quoted at the end of the previous subsection. The case B_b(k) ∤ b is not covered.

**How the proof works.** For j = 0 the modulus is m = k and the remainder is a0 = r < k; write T(k, a0) = k·X_{b,0,M,R} + a0. The triples are as in the previous subsection: kM main triples (res, False, x) and k transient triples (res, True, 0), all reachable. Theorem G separated two residues with one suffix because b^ℓ is invertible modulo k; here gcd(k, b) > 1 and that argument is not available. Instead write res = α·K0 + β with 0 ≤ β < K0, and put u1 = b / B. Two main triples lie in the same class exactly when they have the same β, the same window W_β(α, x) = (x + padz(α·u1 + g) mod M)_{g ∈ I_β}, and the same accept bit (`nc_window_eq_iff_qT_eq_main`). Here I_β is the set of values ⌊(β·b + d) / k⌋ for digits d < b, and padz(q) = z(q) + 1 − len_b(q), where z(q) is the number of zero digits of q in base b. For L ≥ 2, counting windows layer by layer gives M(K0 + 1) + E_β main classes, where a0 = α0·K0 + β0, β* = ⌊(K0 − 1) / u1⌋ and E_β = [β0 ≠ β*] + [β0 = β* and α0 ≥ 1 and B ≥ 3] (`nc_main_count` is the lower bound). A transient either merges with a main triple or fails, and a failed transient forms a class of its own. `nc_fail_set_iff` characterizes the failed residues: 0, the proper prefixes ⌊k / b^t⌋ with 2 ≤ t < L, the residues ⌊a0 / b^ℓ⌋ of the layers ℓ counted by E_R(a0) (only ℓ ≥ 1 when R ≠ 0), and, when R = 0, the prefix c if a0 = c or (B = 2 and a0 = c + K0). `nc_fail_card` counts them. The number of classes is the number of main classes plus the number of failed transients. For R = 0 a case analysis on β0 that relates E_β to the terms for c (`nc_Ebeta_complement`), and for R ≠ 0 a separate case analysis (`f2_Rne_settle`), turn this sum into baseH(a0) (`nc_base_sc`). The case L = 1 has its own counts (`nc_main_count_L1`, `nc_fail_L1`). For j ≥ 1 the proof multiplies the modulus by b one step at a time and uses `M6`. When R ≠ 0 every step adds 1 (`nc_sc_step_ne`). When R = 0 the step i, from m0 = k·b^{i−1} to k·b^i with new remainder r_i, adds 1 + ε_i (`nc_sc_step_zero`). The cases are: r_i ≥ m0 gives 1 by `M6`; r_i = 0 gives 1 because its class is a singleton; a proper prefix ⌊k / b^t⌋ with t ≥ 2 gives 1; the prefix c (t = 1) gives 2; and if r_i has a tier s at m0, its class contains at least two triples and equals the class of r_i + m0·b exactly when s ≡ M − 1 (mod M). `nc_scH_succ_ne` and `nc_scH_succ_zero` in `Recur` show that `scH` grows by the same amounts.

### Nonzero digit at m = k·b^j with gcd(k, b) > 1 and B_b(k) ∣ b

Write m = k·b^j with b ∤ k, as in the previous subsections. Theorem G covers c = 0 with gcd(k, b) = 1. The previous subsection covers c = 0 with gcd(k, b) > 1 and B_b(k) ∣ b. This subsection covers a nonzero digit c with gcd(k, b) > 1 and B_b(k) ∣ b, where B_b(k) = ∏_{p ∣ b} p^{v_p(k)} is the b-part of k. For example b = 6, k = 10 gives B_6(10) = 2, which divides 6. `Proofs/EJC_28_3_P12_NcI_Defs.lean` fixes the definitions and `Proofs/EJC_28_3_P12_NcI_Main.lean` proves the formula. Throughout, b ≥ 2, 1 ≤ c ≤ b − 1, M ≥ 2, 0 ≤ R < M, k ≥ 1, b ∤ k, gcd(k, b) > 1, B_b(k) ∣ b and r < k·b^j.

Put B = B_b(k), K0 = k / B, Q1 = b / B and a0 = ⌊r / b^j⌋. Since B ∣ b and K0 is what remains of k after removing the b-part, gcd(K0, b) = 1 and gcd(K0, Q1) = 1; also Q1 ≥ 2 because b ∤ k. Write c = c1·Q1 + c0 with 0 ≤ c0 < Q1 and 0 ≤ c1 < B. For β < K0 put g_β(d) = ⌊(βb + d) / k⌋ for 0 ≤ d < b, and let D = {β < K0 : g_β is nonconstant and takes the value c0} (`dSetI b c k`). Write a0 = αr·K0 + βr with 0 ≤ αr < B and 0 ≤ βr < K0. The correction term ε' (`epsI b c k a0`) is 1 when βr ∉ D, or when αr ≠ c1 and B ≥ 3, and 0 otherwise. The case B_b(k) ∤ b is not covered.

- `sc_nc_aligned_digit` (theorem I): sc_b((k·b^j)X_{b,c,M,R} + r) = M(K0 + |D|) + ε' + j, with no dependence on R.

In Lean the right-hand side is `scI b c M k j r`.

```lean
def EJC28P12.dSetI (b c k : ℕ) : Finset ℕ :=
  let B := bPart b k
  let K0 := k / B
  let Q1 := b / B
  let c0 := c % Q1
  (Finset.range K0).filter fun beta =>
    (beta * b) / k ≤ c0 ∧ c0 ≤ (beta * b + b - 1) / k ∧
      (beta * b) / k < (beta * b + b - 1) / k

def EJC28P12.epsI (b c k a0 : ℕ) : ℕ :=
  let B := bPart b k
  let K0 := k / B
  let Q1 := b / B
  let c1 := c / Q1
  let ar := a0 / K0
  let br := a0 % K0
  if br ∉ dSetI b c k ∨ (ar ≠ c1 ∧ 3 ≤ B) then 1 else 0

def EJC28P12.scI (b c M k j r : ℕ) : ℕ :=
  let B := bPart b k
  let K0 := k / B
  let a0 := r / b ^ j
  M * (K0 + (dSetI b c k).card) + epsI b c k a0 + j
theorem EJC28P12.sc_nc_aligned_digit (b c M R k j r : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b)
    (hB : bPart b k ∣ b) (hr : r < k * b ^ j) :
    sc (L b c M R (k * b ^ j) r) = scI b c M k j r
```

`bPart` is from the previous subsection. `D` is as above, `ε'` is the correction term, and `scI` is the right-hand side of the formula.

The 5 modules split the proof as follows. `Defs` fixes `dSetI`, `epsI` and `scI`. `Bridge` introduces the digit-counting presenter `δI` on `ZMod M` and proves that it meets the hypotheses of `sc_gen_window_mul`: `δI_zero`, `minimal_δI`, nonemptiness of the counted set, `accP = 1`, and `GenHyp` from `B_b(k) ∣ b` (`L_eq_LP_δI` rewrites `L` in terms of `δI`). `CountAux` gives the window endpoints (`genWindowL_eq`, `genWindowU_eq`), the one-digit form of the window function (`psi_eq_add_aux`, `genPsi_eq_psiFun`), and the layer counts (`nbeta_nonacc_aux` for non-accepting layers, `acc_total_card` for the accepting layer). `Count` states the layer counts (`nbeta_nonacc`, and `nbeta_acc_rest` and `nbeta_acc_D_ge3` for the accepting layer, both from `acc_total_card`) and assembles `count_genGW` from `nbeta_nonacc_aux` and `acc_total_card`. `Main` assembles theorem I from `sc_gen_window_mul` with t = j and `count_genGW`.

**How the proof works.** For j = 0 write a0 = r < k. The digit-counting presenter `δI` is a translation on `ZMod M`: reading a digit d adds 1 when d = c and 0 otherwise, so `δI 0 = 1` when c ≠ 0. `Bridge` checks reachability and separation of states directly: every state t is reached from 0 by a word in which the digit c occurs t times (`reachable_δI`), and two states t ≠ t' are separated because they have different behaviour (`beh_δI_injective`), which gives minimality (`minimal_δI`). With `A1 = gcd(k, b)` one has A1 = B, K1 = k / A1 = K0 and Q1 = b / B when B ∣ b, and `gcd(K0, b) = 1`, which is `GenHyp`; `sc_gen_window_mul` then applies with t = 0. In one digit the window function at layer β evaluates to t + [α = c1]·[g = c0] on its window. Counting distinct window labels layer by layer: a layer β ∉ D contributes M labels and a layer β ∈ D contributes 2M labels (`nbeta_nonacc` and the accepting-layer counts in `Count` and `CountAux`). The accepting layer βr contributes one extra label exactly under the condition defining ε': always when βr ∉ D, and when βr ∈ D only when αr ≠ c1 and B ≥ 3, that is when α has a third value besides c1 and αr (`nbeta_acc_rest`, `nbeta_acc_D_ge3`). Summing over β < K0 gives M(K0 + |D|) + ε' (`count_genGW`). For general j, `Main` applies `sc_gen_window_mul` with t = j and `accP = 1` directly at m = k·b^j, and `count_genGW` at a0 = ⌊r / b^j⌋ gives M(K0 + |D|) + ε' + j.

### Block counts: the Rudin-Shapiro family

This subsection leaves digit counts for a family defined by a block count. In base 2, let `occ11 n` be the number of (possibly overlapping) occurrences of the block 11 in the binary expansion of n, so 111 contributes 2. `XRS M R = {n | occ11 n % M = R}` is the Rudin-Shapiro type set (M = 2, R = 0 is the usual Rudin-Shapiro set). `Proofs/RS_Defs.lean` fixes these definitions, `Proofs/RS_Main.lean` proves the formula, and the language `LRS M R m r` is `0*` followed by the binary expansions of mX + r, with the same `sc` as above. Throughout, M ≥ 2, 0 ≤ R < M, k is odd, z ≥ 0 and r < k·2^z.

Write m = k·2^z with k odd, h = (k − 1) / 2 = ⌊k / 2⌋, a = ⌊r / 2^(z−1)⌋ (for z ≥ 1). The theorem gives `sc (LRS M R (k * 2 ^ z) r) = scRS M k z r`, with no dependence on R, where `scRS M k z r` is M(k + 1) when z = 0 and r ≤ h, M(k + 1) + 2 when z = 0 and r > h, and M(k + 1) + e(a) when z ≥ 1, with e(a) = z − 1 if a = h, z if a < k and a ≠ h, 2z if a = k, and 2z + 2 if a > k.

- `sc_rs` (theorem RS): for z = 0 the value is M(k + 1) + 2[r > h]; for z ≥ 1 it is M(k + 1) + e(a) as above, independent of R.

```lean
def RS.occ11 (n : ℕ) : ℕ :=
  (Nat.digits 2 (Nat.land n (n / 2))).count 1

def RS.XRS (M R : ℕ) : Set ℕ := {n | occ11 n % M = R}

def RS.LRS (M R m r : ℕ) : Set (List (Fin 2)) :=
  {w | ∃ n ∈ XRS M R, val 2 w = m * n + r}

def RS.scRS (M k z r : ℕ) : ℕ :=
  if z = 0 then
    M * (k + 1) + (if (k - 1) / 2 < r then 2 else 0)
  else
    let a := r / 2 ^ (z - 1)
    let h := (k - 1) / 2
    M * (k + 1) +
      (if a = h then z - 1
       else if a < k then z
       else if a = k then 2 * z
       else 2 * z + 2)

theorem RS.sc_rs (M R k z r : ℕ)
    (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1) (hr : r < k * 2 ^ z) :
    sc (LRS M R (k * 2 ^ z) r) = scRS M k z r
```

`occ11` is as above, `XRS` is the set itself, `scRS` is the right-hand side of the formula, and `LRS` is the language.

The 6 modules split the proof as follows. `Defs` fixes `occ11`, `XRS`, `LRS` and `scRS`. `Occ` proves the recursions for `occ11` (`occ11_two_mul_add`, `occ11_mul_two_add`), the block concatenation `occ11_block`, the attainability family `Bfam` with `occ11_Bfam`, and introduces the X-automaton state `xsOf` with its one-digit transition `feedDigit`, including reachability (`exists_q_state`). `Coord` defines the coordinate DFA: a prefix N has coordinate `coord M m N = (N % m, xsOf M (N / m))`, two prefixes with the same coordinate have the same quotient (`qRS_det`), and the number of distinct quotients is the cardinality reported by `sc_eq_card_qRS`. `Odd` classifies the quotients for odd modulus k by layers (`effCnt`, `accBit`, `oddKey`): sufficiency (`oddKey_suff`), necessity (`oddKey_necc`) and reachability (`oddKey_reachable`) give `sc_odd`, the z = 0 case. `Step` proves the one-step multiply-by-2 increment `sc_step`: the quotient identity `qRS_step_mem` and the increment δ below. `Main` assembles theorem RS by induction on z from `sc_odd` and `sc_step`, with the arithmetic steps `arith_step_zero` and `arith_step_succ`.

**How the proof works.** `Occ` gives the two parts that the rest uses: an X-automaton presenter (states `xsOf`, transitions `feedDigit`; digit 1 is not injective, since the states (0, c) and (1, c − 1) both map to (1, c); the presenter has 2M + 1 states, and under minimisation the unstarted state (0, 0, 0) merges with (1, 0, 0), so the minimal automaton has 2M states, although no Lean theorem here proves that minimality) and, in the block form `occ11_block`, the concatenation rule with its boundary term. `Coord` turns this into a coordinate DFA for mX + r: the coordinate of a prefix N is (N mod m, xsOf (N / m)), and `qRS_det` says the left quotient depends only on it. For odd modulus, `Odd` sorts the coordinates of each layer β < k by the effective count `effCnt`: the key `oddKey` is a right congruence (`oddKey_suff`), different keys give different quotients (`oddKey_necc`), and every key is reached (`oddKey_reachable`); counting keys gives `sc_odd`. `Step` then handles one multiplication by 2: writing r' = 2r + d0, the increment δ of `sc_step` is 0 when m is odd and r' = (m − 1) / 2, 1 when m is odd and r' < m with r' ≠ (m − 1) / 2, and 2 when r' ≥ m; for even m it is 1 when r' < m and 2 when r' ≥ m. `Main` iterates this step from the odd case and checks that the accumulated increments match the branches of `scRS`. The automaton of X here is not a permutation automaton (digit 1 is not injective, as just noted), so the theorems of the Permutation automata sections below do not apply; the layer classification in `Odd` is where the non-injectivity shows up.

### Block counts in bases b ≥ 3

In base b ≥ 3, let `occTD b n` be the number of (possibly overlapping) occurrences of the block cc, c = b − 1, in the base b expansion of n, so three consecutive digits c contribute 2. `XTD b M R = {n | occTD b n % M = R}` is the associated set, and the language `LTD b M R m r` is `0*` followed by the base b expansions of mX + r, with the same `sc` as above. `Proofs/TD_Defs.lean` fixes these definitions and `Proofs/TD_Main.lean` proves the formula. Throughout, M ≥ 2, 0 ≤ R < M, z ≥ 0, m = k·b^z with gcd(k, b) = 1, and r < k·b^z. Write t = ⌊k(b − 1)/b⌋ and, for z ≥ 1, a = ⌊r / b^(z−1)⌋. The theorem gives `sc (LTD b M R (k * b ^ z) r) = scTD b M k z r`, with no dependence on R, where `scTD b M k z r` is M(k + 1) + 2[r > t] when z = 0, and M(k + 1) + z(1 + [a ≥ k(b − 1)]) + 2[a ≥ b(t + 1)] when z ≥ 1. The two branches are kept separate: the z ≥ 1 formula is not used at z = 0.

- `sc_td` (theorem TD): for z = 0 the value is M(k + 1) + 2[r > t]; for z ≥ 1 it is M(k + 1) + z(1 + [a ≥ k(b − 1)]) + 2[a ≥ b(t + 1)], independent of R.

At b = 2 the z = 0 branch agrees with theorem RS above (t = (k − 1)/2 = h for odd k), but the z ≥ 1 branch differs from it exactly when a = h: theorem RS gives M(k + 1) + z − 1 there, the expression above would give M(k + 1) + z. This is why the theorem assumes b ≥ 3, where a digit strictly between 0 and c is available.

```lean
def TD.occTDList (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if x = c ∧ y = c then 1 else 0) + occTDList c (y :: rest)

def TD.occTD (b n : ℕ) : ℕ :=
  occTDList (b - 1) (Nat.digits b n)

def TD.XTD (b M R : ℕ) : Set ℕ := {n | occTD b n % M = R}

def TD.LTD (b M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XTD b M R, val b w = m * n + r}

def TD.scTD (b M k z r : ℕ) : ℕ :=
  let t := k * (b - 1) / b
  if z = 0 then
    M * (k + 1) + (if t < r then 2 else 0)
  else
    let a := r / b ^ (z - 1)
    M * (k + 1) +
      (z * (1 + (if k * (b - 1) ≤ a then 1 else 0)) +
        (if b * (t + 1) ≤ a then 2 else 0))

theorem TD.sc_td (b M R k z r : ℕ)
    (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b)
    (hr : r < k * b ^ z) :
    sc (LTD b M R (k * b ^ z) r) = scTD b M k z r
```

`occTDList` counts overlapping adjacent pairs in a digit list, `occTD` applies it to `Nat.digits b n`, `XTD` is the set itself, `scTD` is the right-hand side of the formula, and `LTD` is the language.

The 6 modules split the proof as follows. `Defs` fixes `occTDList`, `occTD`, `XTD`, `LTD` and `scTD`, with the membership criterion `mem_LTD_iff`. `Occ` proves the recursions for `occTD` (`occTD_mul_add`, `occTD_mul`), the block concatenation `occTD_block`, the attainability families `Ffam`, `Gfam` and `Hfam` with `occTD_Ffam`, `occTD_Gfam` and `occTD_Hfam`, and introduces the X-automaton state `xsOf` with its one-digit transition `feedDigit`, including reachability (`exists_q_state` and `exists_q_lastdigit`). `Coord` defines the coordinate DFA: a prefix N has coordinate `coord b M m N = (N % m, xsOf b M (N / m))`, two prefixes with the same coordinate have the same quotient (`qTD_det`), and the number of distinct quotients is the cardinality reported by `sc_eq_card_qTD`. `Coprime` classifies the quotients for modulus k coprime to b by layers (`thresh`, `effCnt`, `accBit`, `copKey`): sufficiency (`copKey_suff`), necessity (`copKey_necc`) and reachability (`copKey_reachable`) give `sc_coprime`, the z = 0 case, via the key count `copKey_card`. `Step` proves the one-step multiply-by-b increment `sc_step`: the quotient identity `qTD_step_mem` and the increment δ = 1 + [(b·r + d0) / m = b − 1] below. `Main` assembles theorem TD by induction on z from `sc_coprime` and `sc_step`, with the arithmetic steps `arith_step_zero` and `arith_step_succ`.

**How the proof works.** `Occ` gives the two parts that the rest uses: an X-automaton presenter (states `xsOf`, transitions `feedDigit`; the presenter described here is not claimed to be minimal, and no Lean theorem here proves minimality of this presenter) and, in the block form `occTD_block`, the concatenation rule with its boundary term. `Coord` turns this into a coordinate DFA for mX + r: the coordinate of a prefix N is (N mod m, xsOf (N / m)), and `qTD_det` says the left quotient depends only on it. For modulus k coprime to b, `Coprime` sorts the coordinates of each layer β < k by the effective count `effCnt` at the threshold `thresh b k = ⌊k(b − 1)/b⌋`: the key `copKey` is a right congruence (`copKey_suff`), different keys give different quotients (`copKey_necc`), and every key is reached (`copKey_reachable`); counting keys gives `sc_coprime`. `Step` then handles one multiplication by b: writing r' = b·r + d0, the increment δ of `sc_step` is 1 + [q0 = c] where q0 = ⌊r' / m⌋ and c = b − 1, so δ is 1 when q0 < c and 2 when q0 = c. `Main` iterates this step from the coprime case and checks that the accumulated increments match the branches of `scTD`. The proof of `sc_step` in `TD_Step` uses `set_option maxHeartbeats 1600000 in`. The automaton of X here is not a permutation automaton (digit c is not injective: for any 1 ≤ μ < M, the states (0, μ) and (1, μ − 1) in the counting component both map to (1, μ) under the transition that reads digit c after a started prefix), so the theorems of the Permutation automata sections below do not apply; the layer classification in `Coprime` is where the non-injectivity shows up.

### Repeated-digit blocks dd in bases b ≥ 3

In base b ≥ 3, let `occDD b d n` be the number of (possibly overlapping) occurrences of the block dd in the base b expansion of n, where 1 ≤ d ≤ b − 1, so three consecutive digits d contribute 2. `XDD b d M R = {n | occDD b d n % M = R}` is the associated set, and the language `LDD b d M R m r` is `0*` followed by the base b expansions of mX + r, with the same `sc` as above. `Proofs/DD_Defs.lean` fixes these definitions and `Proofs/DD_Main.lean` proves the formula. Throughout, M ≥ 2, 0 ≤ R < M, z ≥ 0, m = k·b^z with gcd(k, b) = 1, and r < k·b^z. Write t1 = ⌊kd/b⌋ and t2 = ⌊k(d+1)/b⌋ and, for z ≥ 1, r0 = ⌊r / b^z⌋ and a = ⌊r / b^(z−1)⌋. The theorem gives `sc (LDD b d M R (k * b ^ z) r) = scDD b d M k z r`, with no dependence on R, where `scDD b d M k z r` is M(k + 1) + M[t1 < t2 < k] + 2[t1 < r < t2] when z = 0, and M(k + 1) + M[t1 < t2 < k] + 2[t1 < r0 < t2] + z(1 + [kd ≤ a < k(d+1)]) when z ≥ 1. The two branches are kept separate: the z ≥ 1 formula is not used at z = 0. When t1 < t2 < k the middle layer count gains a full extra M; at d = b − 1 one has t2 = k, so this term vanishes and the formula reduces to theorem TD above (`scDD_b_sub_one`).

- `sc_dd` (theorem DD): for z = 0 the value is M(k + 1) + M[t1 < t2 < k] + 2[t1 < r < t2]; for z ≥ 1 it is M(k + 1) + M[t1 < t2 < k] + 2[t1 < r0 < t2] + z(1 + [kd ≤ a < k(d+1)]), independent of R.

```lean
def DD.occDD (b d n : ℕ) : ℕ :=
  TD.occTDList d (Nat.digits b n)

def DD.XDD (b d M R : ℕ) : Set ℕ := {n | occDD b d n % M = R}

def DD.LDD (b d M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XDD b d M R, val b w = m * n + r}

def DD.scDD (b d M k z r : ℕ) : ℕ :=
  let t1 := k * d / b
  let t2 := k * (d + 1) / b
  let base := M * (k + 1) + (if t1 < t2 ∧ t2 < k then M else 0)
  if z = 0 then
    base + (if t1 < r ∧ r < t2 then 2 else 0)
  else
    let a := r / b ^ (z - 1)
    let r0 := r / b ^ z
    base + (if t1 < r0 ∧ r0 < t2 then 2 else 0) +
      z * (1 + (if k * d ≤ a ∧ a < k * (d + 1) then 1 else 0))

theorem DD.sc_dd (b d M R k z r : ℕ)
    (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd2 : d < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (LDD b d M R (k * b ^ z) r) = scDD b d M k z r
```

`occDD` counts overlapping adjacent pairs dd in `Nat.digits b n` (via `TD.occTDList d`), `XDD` is the set itself, `scDD` is the right-hand side of the formula, and `LDD` is the language.

The 6 modules split the proof as follows. `Defs` fixes `occDD`, `XDD`, `LDD` and `scDD`, with the membership criterion `mem_LDD_iff`. `Occ` proves the recursions for `occDD` (`occDD_mul_add`, `occDD_mul`), the block concatenation `occDD_block`, the attainability families `Ffam`, `Gfam` and `Hfam` with `occDD_Ffam`, `occDD_Gfam` and `occDD_Hfam`, and introduces the X-automaton state `xsOf` with its one-digit transition `feedDigit`, including reachability (`exists_q_state` and `exists_q_lastdigit`). `Coord` defines the coordinate DFA: a prefix N has coordinate `coord b d M m N = (N % m, xsOf b d M (N / m))`, two prefixes with the same coordinate have the same quotient (`qDD_det`), and the number of distinct quotients is the cardinality reported by `sc_eq_card_qDD`. `Coprime` classifies the quotients for modulus k coprime to b by layers (`t1Of`, `t2Of`, `effCnt`, `accBit`, `copKey`): sufficiency (`copKey_suff`), necessity (`copKey_necc`) and reachability (`copKey_reachable`) give `sc_coprime`, the z = 0 case, via the key count `copKey_card`. `Step` proves the one-step multiply-by-b increment `sc_step`: the quotient identity `qDD_step_mem` and the increment Δ = 1 + [q0 = d] below. `Main` assembles theorem DD by induction on z from `sc_coprime` and `sc_step`, with the arithmetic steps `arith_step_zero` and `arith_step_succ`, and proves the reduction `scDD_b_sub_one` to theorem TD at d = b − 1.

**How the proof works.** `Occ` gives the two parts that the rest uses: an X-automaton presenter (states `xsOf`, transitions `feedDigit`; the presenter described here is not claimed to be minimal, and no Lean theorem here proves minimality of this presenter) and, in the block form `occDD_block`, the concatenation rule with its boundary term. `Coord` turns this into a coordinate DFA for mX + r: the coordinate of a prefix N is (N mod m, xsOf (N / m)), and `qDD_det` says the left quotient depends only on it. For modulus k coprime to b, `Coprime` sorts the coordinates of each layer β < k by the effective count `effCnt` between the two threshold layers t1 = ⌊kd/b⌋ and t2 = ⌊k(d+1)/b⌋: the hitting interval is split at d·b^(L−1) and (d+1)·b^(L−1), the effective interval is the open interval (t1, t2), and when t1 < t2 < k there is one extra full layer, which contributes the term M[t1 < t2 < k]. The key `copKey` is a right congruence (`copKey_suff`), different keys give different quotients (`copKey_necc`), and every key is reached (`copKey_reachable`); counting keys gives `sc_coprime`. `Step` then handles one multiplication by b: writing r' = b·r + d0, the increment Δ of `sc_step` is 1 + [q0 = d] where q0 = ⌊r' / m⌋, so Δ is 1 when q0 ≠ d and 2 when q0 = d; in the q0 ≠ d branch the splitting digit ℓ1 ∉ {d, q0} exists because b ≥ 3 and d ≠ q0 there. `Main` iterates this step from the coprime case and checks that the accumulated increments match the branches of `scDD`. The proof of `sc_step` in `DD_Step` uses `set_option maxHeartbeats 1600000 in`. The automaton of X here is not a permutation automaton (digit d is not injective: for any 1 ≤ μ < M, the states (0, μ) and (1, μ − 1) in the counting component both map to (1, μ) under the transition that reads digit d after a started prefix), so the theorems of the Permutation automata sections below do not apply; the layer classification in `Coprime` is where the non-injectivity shows up.

### Two-digit blocks de with distinct digits in bases b ≥ 3

In base b ≥ 3, let `occDE b d e n` be the number of occurrences of the block de in the base b expansion of n, where d ≠ e, 1 ≤ d ≤ b − 1 and 0 ≤ e ≤ b − 1. Since d ≠ e, two occurrences of de cannot overlap, so the overlapping and non-overlapping counts agree. `XDE b d e M R = {n | occDE b d e n % M = R}` is the associated set, and the language `LDE b d e M R m r` is `0*` followed by the base b expansions of mX + r, with the same `sc` as above. `Proofs/DE_Defs.lean` fixes these definitions and `Proofs/DE_Main.lean` proves the formula. Throughout, M ≥ 2, 0 ≤ R < M, z ≥ 0, m = k·b^z with gcd(k, b) = 1, and r < k·b^z. Write u1 = ⌊ke/b⌋ and u2 = ⌊k(e+1)/b⌋ for e ≥ 1, s = ⌊k/b⌋ for e = 0, and write r0 = ⌊r / b^z⌋ (so r0 = r when z = 0). For the j-th multiplier step (1 ≤ j ≤ z) write r_j = ⌊r / b^(z−j)⌋, m_{j−1} = k·b^(j−1), q0_j = ⌊r_j / m_{j−1}⌋ and s0_j = r_j mod m_{j−1}. The theorem gives `sc (LDE b d e M R (k * b ^ z) r) = scDE b d e M k z r`, with no dependence on R. For e ≥ 1 the base term is M(k + 1) + M[u1 < u2 < k] + 2[u1 < r0 < u2], and the step sum over j = 1, …, z adds Δ_j = 1 + [q0_j = e] − corr_j, where corr_j = 0 for j ≥ 2 and corr_1 = 1 if and only if q0_1 = d and s0_1 ∈ {u1, u2} ∩ [0, k), else 0. For e = 0 the base term is M(k + 1) + 2[r0 < s], and the step sum adds Δ'_j = 1 + [q0_j = 0] − corr'_j, where corr'_j = 0 for j ≥ 2 and corr'_1 = 1 if and only if q0_1 = d and s0_1 = s, else 0. The case d = e is theorem DD above and is outside this theorem; the case d = 0 is also outside this theorem.

- `sc_de` (theorem DE): the value is `scDE b d e M k z r` as defined below, independent of R.

```lean
def DE.occDEList (d e : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if x = e ∧ y = d then 1 else 0) + occDEList d e (y :: rest)

def DE.occDE (b d e n : ℕ) : ℕ :=
  occDEList d e (Nat.digits b n)

def DE.XDE (b d e M R : ℕ) : Set ℕ := {n | occDE b d e n % M = R}

def DE.LDE (b d e M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XDE b d e M R, val b w = m * n + r}

def DE.scDE (b d e M k z r : ℕ) : ℕ :=
  let step : ℕ → ℕ := fun i =>
    let j := i + 1
    let rj := r / b ^ (z - j)
    let mj := k * b ^ (j - 1)
    let q0 := rj / mj
    let s0 := rj % mj
    let corr : ℕ :=
      if j = 1 ∧ q0 = d ∧
          (if e ≥ 1 then s0 = k * e / b ∨ s0 = k * (e + 1) / b
           else s0 = k / b)
        then 1 else 0
    1 + (if q0 = e then 1 else 0) - corr
  let steps : ℕ := if z = 0 then 0 else ∑ i ∈ Finset.range z, step i
  let r0 : ℕ := if z = 0 then r else r / b ^ z
  if e ≥ 1 then
    let u1 := k * e / b
    let u2 := k * (e + 1) / b
    M * (k + 1) + (if u1 < u2 ∧ u2 < k then M else 0) +
      (if u1 < r0 ∧ r0 < u2 then 2 else 0) + steps
  else
    let s := k / b
    M * (k + 1) + (if r0 < s then 2 else 0) + steps

theorem DE.sc_de (b d e M R k z r : ℕ)
    (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd2 : d < b) (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (LDE b d e M R (k * b ^ z) r) = scDE b d e M k z r
```

`occDEList` counts adjacent pairs (e, d) in LSD-first order, which is the block de read MSD-first; `occDE` is that count for `Nat.digits b n`, `XDE` is the set itself, `scDE` is the right-hand side of the formula, and `LDE` is the language.

The 6 modules split the proof as follows. `Defs` fixes `occDEList`, `occDE`, `XDE`, `LDE` and `scDE`, with the membership criterion `mem_LDE_iff`. `Occ` proves the recursions for `occDE` (`occDE_mul_add`, and `occDE_mul` for e ≥ 1), the block concatenation `occDE_block`, the attainability families `FfamDE`, `GfamDE` and `HfamDE` with `occDE_FfamDE`, `occDE_GfamDE` and `occDE_HfamDE`, and introduces the X-automaton state `xsOfDE` with its one-digit transition `feedDigitDE`, including reachability (`exists_q_stateDE` and `exists_q_lastdigitDE`). `Coord` defines the coordinate DFA: a prefix N has coordinate `coordDE b d e M m N = (N % m, xsOfDE b d e M (N / m))`, two prefixes with the same coordinate have the same quotient (`qDE_det`), and the number of distinct quotients is the cardinality reported by `sc_eq_card_qDE`. `Coprime` classifies the quotients for modulus k coprime to b by layers (`u1Of`, `u2Of`, `sOf`, `effCnt`, `effCnt0`, `accBit`, `copKey`, `copKey0`): sufficiency (`copKey_suff`, `copKey0_suff`), necessity (`copKey_necc`, `copKey0_necc`) and reachability (`copKey_reachable`) give `sc_coprime` and `sc_coprime0`, the z = 0 cases, via the key counts. `Step` proves the one-step multiply-by-b increment: the quotient identity `qDE_lift_iff`, the three branches for q0 = e, q0 ∉ {d, e} and q0 = d (with the fibre lemma `fibre_all_t1`), the partner lemmas `exists_partner_j1` and `exists_partner_jge2` with `endpoint_eps` and `carry_band`, and the assembled steps `sc_step_j1`, `sc_step_j1_0` and `sc_step_jge2`. `Main` assembles theorem DE by induction on z from `sc_coprime`/`sc_coprime0` and the step lemmas, with the arithmetic steps `arith_step_zero`, `arith_step_zero0`, `arith_step_succ` and `arith_step_succ0`, the chain identity `chain_id`, and the sum expansion `scDE_expand`.

**How the proof works.** `Occ` gives the two parts that the rest uses: an X-automaton presenter (states `xsOfDE`, transitions `feedDigitDE`; the presenter described here is not claimed to be minimal, and no Lean theorem here proves minimality of this presenter) and, in the block form `occDE_block`, the concatenation rule with its boundary term. The successor rule is where the two digits separate: reading a carry digit κ sends the count μ to μ + ℓ[κ = e] and the last-digit flag to [κ = d], so e governs the carry criterion and d governs the block boundary. `Coord` turns this into a coordinate DFA for mX + r: the coordinate of a prefix N is (N mod m, xsOfDE (N / m)), and `qDE_det` says the left quotient depends only on it. For modulus k coprime to b, `Coprime` sorts the coordinates of each layer β < k by the effective count between the threshold layers: for e ≥ 1 the thresholds are u1 = ⌊ke/b⌋ and u2 = ⌊k(e+1)/b⌋, the hitting interval is split at e·b^(L−1) and (e+1)·b^(L−1), and when u1 < u2 < k there is one extra full layer, which contributes the term M[u1 < u2 < k]; for e = 0 the thresholds collapse to the single full layer s = ⌊k/b⌋ and the effective zone is β < s. The keys `copKey` and `copKey0` are right congruences (`copKey_suff`, `copKey0_suff`), different keys give different quotients (`copKey_necc`, `copKey0_necc`), and every key is reached (`copKey_reachable`); counting keys gives `sc_coprime` and `sc_coprime0`. `Step` then handles one multiplication by b: writing r' = b·r + d0 and q0 = ⌊r' / m⌋, the increment Δ is 2 when q0 = e, 1 when q0 ∉ {d, e}, and for q0 = d it is 1 except at the first step j = 1, where it is 0 exactly on the full layers of the coprime classification (the correction corr_1, resp. corr'_1 for e = 0); for j ≥ 2 the partner at the member layer always exists, by the carry-band identity `[κ_c = e] = ε*(ρ)` (`carry_band`, with `endpoint_eps`), after one digit. The accbit subcase at j = 1 cannot occur when q0_1 = d (`accbit_impossible`, `accbit_impossible0`), so no further correction arises. `Main` iterates these steps from the coprime case and checks, via the chain identity `chain_id`, that the accumulated increments match the branches of `scDE`; the value is independent of R. Five proofs in `DE_Step` use `set_option maxHeartbeats 1600000 in`. The automaton of X here is not a permutation automaton (digit e is not injective: for any 1 ≤ μ < M, the states with flag 1 and count μ − 1 and flag 0 and count μ in the counting component both map, under the transition that reads digit e after a started prefix, to flag 0 and count μ), so the theorems of the Permutation automata sections below do not apply; the layer classification in `Coprime` is where the non-injectivity shows up.

### The block cc for aligned noncoprime multipliers

In base b ≥ 3, let `occTD b n` be the number of (possibly overlapping) occurrences of the block cc, c = b − 1, in the base b expansion of n, as in theorem TD above (the same `TD.occTD`, `TD.XTD` and `TD.LTD`). Theorem TD assumes gcd(k, b) = 1 at the multiplier m = k·b^z. Theorem NCTD covers the aligned noncoprime case: b ≥ 3, M ≥ 2, 0 ≤ R < M, z ≥ 0, r < k·b^z, with b ∤ k, gcd(k, b) > 1, and B = B_b(k) = gcd(k, b^k) dividing b. Write B for that gcd (the b-part of k), K0 = k / B, and r0 = ⌊r / b^z⌋. The theorem gives `sc (TD.LTD b M R (k * b ^ z) r) = scNCTD b M k z r`, with no dependence on R, where `scNCTD b M k z r` is M(K0 + 2) + eNCTD b k r0, plus [z ≥ 1]·z(1 + [⌊r / b^(z−1)⌋ ≥ k(b − 1)]). The error term eNCTD b k r0 lies in {0, 1, 2, 4} and does not depend on M or R; its four clauses are written out in the definition below. The case B ∤ b of gcd(k, b) > 1 is outside this theorem. `Proofs/NCTD_Defs.lean` fixes `Bpart`, `eNCTD` and `scNCTD`, and `Proofs/NCTD_Main.lean` proves `sc_nctd`.

- `sc_nctd` (theorem NCTD): sc = M(K0 + 2) + e(r0) + [z ≥ 1]·z(1 + [⌊r / b^(z−1)⌋ ≥ k(b − 1)]), with K0 = k / B_b(k) and e(r0) ∈ {0, 1, 2, 4} as in `eNCTD`, independent of R.

```lean
def NCTD.Bpart (b k : ℕ) : ℕ :=
  Nat.gcd k (b ^ k)

def NCTD.eNCTD (b k r0 : ℕ) : ℕ :=
  let B := Bpart b k
  let K0 := k / B
  let Q1 := b / B
  let t := k * (b - 1) / b
  let t0 := K0 * (b - 1) / b
  let alpha := r0 / K0
  let s := r0 % K0
  let denom := b * Q1
  let dip := K0 - (K0 + denom - 1) / denom
  let s2 := t + 1 - (B - 1) * K0
  let s4 := if s2 < K0 then s2 + (K0 - s2) % b else K0
  if alpha = B - 1 ∧ r0 = t ∧ s = t0 then 0
  else if B = 2 ∧ alpha = 0 ∧ s = dip then 0
  else if alpha = B - 1 then
    if t < r0 ∧ s4 < K0 ∧ s4 ≤ s then 4
    else if t < r0 then 2
    else 1
  else 1

def NCTD.scNCTD (b M k z r : ℕ) : ℕ :=
  let K0 := k / Bpart b k
  M * (K0 + 2) + eNCTD b k (r / b ^ z) +
    (if z = 0 then 0
     else z * (1 + (if k * (b - 1) ≤ r / b ^ (z - 1) then 1 else 0)))

theorem NCTD.sc_nctd (b M R k z r : ℕ)
    (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k * b ^ z) :
    sc (TD.LTD b M R (k * b ^ z) r) = scNCTD b M k z r
```

`Bpart` is B_b(k) for k ≥ 1, `eNCTD` is the error term e(r0) in {0, 1, 2, 4} (the four clauses in order: the top t-layer, the B = 2 dip, the top block with the s4 threshold, and the generic case), `scNCTD` is the right-hand side of the formula, and the language is `TD.LTD`, the same language as in theorem TD. The block writes the `NCTD.`-qualified heads, following the TD/DD blocks above; in the sources the same definitions sit inside `namespace NCTD`.

The 20 modules split the proof as follows. `Defs` fixes `Bpart`, `eNCTD` and `scNCTD`. `Arith` (Lemma A) does the alignment arithmetic: B < b, δ = k(b − 1) − b·t ≥ 1, the decomposition of t, gcd(K0, b) = 1, the carry criterion, and the closed form of s4. `Key` (Lemma B) defines the key `ncKey`: its first component is s = β mod K0, with the tag values for the β < t, β = t and β > t cases and the `nxt` component for crossed predecessors. `Hit` (Lemma C) builds the hitting suffixes (`hit_upper`, `hit_lower`, `hitting_eps`) and proves reachability (`ncKey_reachable`). `Top` (Lemma D) classifies the top block β > t into merged, isolated (s = s*) and crossed (s > s*) cases, defines `layerKeysNC` and `crossed_predecessor`, and counts the layer keys (`layerKeysNC_card`). `Sem` collects the shared semantic helpers (`ncKey_xsOf`, `key_succ`, `carry_c_iff`). `Suff` (Lemma B) proves that equal keys give equal quotients (`ncKey_suff`). `Necc` (Lemma C) proves the converse (`ncKey_necc`). `CardDefs` defines the six predicted key families (`mfKeys`, `isoKeys`, `orphKeys`, `fullKeys`, `accKeys`, `nxtKeys`) and their union `predKeys`. `CardAcc` computes the `acc` contribution `acc_extra_eq_eNCTD`. `CardE` identifies the total error term with `eNCTD` (`eNCTD_eq`). `CardPred` counts `predKeys` (`card_predKeys`); two of its proofs use `set_option maxHeartbeats 400000 in`. `CardSum` adds the contributions over s (`total_eNCTD`). `CardSub` shows every realized key lies in `predKeys` (`s_keys_sub`). `CardSupA` shows the mf/iso/orph families occur (`mf_sub`, `iso_sub`, `orph_sub`). `CardSupB` shows the full/acc/nxt families occur (`full_sub`, `acc_sub`, `nxt_sub`). `CardSet` assembles `s_eq_keys`. `Card` counts all keys (`ncKey_card`). `Zero` assembles the z = 0 case `sc_zero`. `Main` iterates the multiply-by-b step `TD.sc_step` over z (`arith_step_zero_nc`, `arith_step_succ_nc`) to `sc_nctd`.

**How the proof works.** `Defs` and `Arith` fix the setting: B = B_b(k) divides b, K0 = k / B is coprime to b, and the threshold t = ⌊k(b − 1)/b⌋ lies in the top block, with δ ≥ 1. The rest of the proof reuses theorem TD as proved: the X-automaton presenter and the coordinate DFA for mX + r, where a prefix N has coordinate (N mod k, xsOf (N / k)) at the multiplier k. `Key` then describes a left quotient at modulus k by a key whose first component is not the layer β itself but s = β mod K0: the B layers with the same s (one per block α = 0, …, B − 1) merge into one key family, because one multiplication by b sends β to a successor layer and a carry that depend only on (s, d), and the carry equals c exactly when the layer is in the top block and b·s + d ≥ b·s_t + δ, where s_t = t − (B − 1)·K0. `Top` splits the top block β > t by the same s: merged layers (s < s*), the isolated layer s = s*, whose successors also hit t, and crossed layers (s > s*), whose successors all stay above t; the count `M(K0 + 2)` is the merged family (M per s) plus 2M further classes: the t-orphan and the s*-isolated families when ⌈K0 / (b / B)⌉ > 1, and the full split of the t-layer otherwise. The remaining error term e(r0) ∈ {0, 1, 2, 4} comes from the acceptance and `nxt` components of the key: generically the acceptance bit splits one class (+1); at the top layer r0 > t it splits two (+2), and the `nxt` component splits two more crossed classes exactly when a crossed predecessor of r0 exists, which the s4 threshold in `eNCTD` records (+4 in that case); at the exceptional points `eNCTD` is 0, namely at the top t-layer (clause 1) and in the B = 2 dip (clause 2), where the acceptance bit is already constant on its class. `Hit` and `Necc` prove necessity with hitting suffixes: different s are separated modulo K0 (b is a unit modulo K0, though not modulo k), and different recorded values are separated on the ε side prescribed by the layer. `Suff` checks that the key is a right congruence, so the key classes are exactly the left quotients, and `Card` counts them to `sc_zero` at z = 0. `Main` then iterates the one-step increment of `TD.sc_step` (1 + [⌊r' / m⌋ = c], which needs no coprimality) from modulus k to k·b^z; each of the z steps contributes 1 + [⌊r / b^(z−1)⌋ ≥ k(b − 1)], with the same indicator at every step. Two proofs in `CardPred` use `set_option maxHeartbeats 400000 in`. The automaton of X here is not a permutation automaton (digit c is not injective, as in theorem TD), so the theorems of the Permutation automata sections below do not apply; the presenter described here is not claimed to be minimal, and no Lean theorem here proves minimality of this presenter. The language is the same as in theorem TD; only the multiplier hypothesis changes, from gcd(k, b) = 1 to the aligned case. The non-aligned case B ∤ b remains open.

### Group-valued digit sums

`Proofs/GroupSC_*.lean` (13 modules, and `GroupSC_Joint` for the joint count) replace the digit count by a sum of weights in a finite abelian group. Let `G` be a finite `AddCommGroup`, `b ≥ 2`, `φ : ℕ → G` with `φ 0 = 0`, and `S ⊆ G`. Put `Φ(n) = Σ_{d ∈ rep_b(n)} φ(d)`, `H = ⟨φ(A_b)⟩`, `U = S ∩ H`, `K = {h ∈ H : U + h = U}`, `γ = [H : K]` and `t = |U| / |K|`. In Lean these are `GroupSC.Hgen`, `GroupSC.Utar`, `GroupSC.Kstab`, `GroupSC.cIdx` (for `γ`) and `GroupSC.tCnt`, and the language is `GroupSC.LG b φ S m r = {w | ∃ n, Φ(n) ∈ S ∧ val b w = m * n + r}` with the same `sc` as above. The condition `φ 0 = 0` is the analogue of the condition `c ≠ 0` on the counted digit `c`.

```lean
theorem GroupSC.sc_LG_empty (b : ℕ) (φ : ℕ → G) (S : Set G) (hb : 2 ≤ b)
    (hU : Utar b φ S = ∅) (m r : ℕ) :
    sc (LG b φ S m r) = 1
theorem GroupSC.sc_LG_aligned (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hU : (Utar b φ S).Nonempty) :
    sc (LG b φ S (k * b ^ z) r) = k * cIdx b φ S + z * tCnt b φ S
theorem GroupSC.sc_LG_mul_base (b : ℕ) (φ : ℕ → G) (S : Set G) (m r d0 : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LG b φ S (m * b) (b * r + d0)) = sc (LG b φ S m r) + tCnt b φ S
theorem GroupSC.sc_LG_mul_pow (b : ℕ) (φ : ℕ → G) (S : Set G) (m z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m * b ^ z) :
    sc (LG b φ S (m * b ^ z) r) = sc (LG b φ S m (r / b ^ z)) + z * tCnt b φ S
theorem GroupSC.sc_LG_t1 (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (ht : tCnt b φ S = 1) :
    sc (LG b φ S (k * b ^ z) r) = k * cIdx b φ S + z
theorem GroupSC.sc_LG_coset (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (K₀ : AddSubgroup G) (a : G)
    (hU : ∀ x, x ∈ Utar b φ S ↔ x - a ∈ K₀) :
    sc (LG b φ S (k * b ^ z) r) = k * K₀.relIndex (Hgen b φ) + z
theorem GroupSC.sc_LG_singleton (b : ℕ) (φ : ℕ → G) (s : G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hs : s ∈ Hgen b φ) :
    sc (LG b φ {s} (k * b ^ z) r) = Nat.card (Hgen b φ) * k + z
theorem GroupSC.sc_weighted (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (R : ℤ) (k z r : ℕ)
    (hb : 2 ≤ b) (hM : 0 < M) (hw0 : w 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) :
    sc (Lw b w M R (k * b ^ z) r) =
      if (gW b w M : ℤ) ∣ R then M / gW b w M * k + z else 1
theorem GroupSC.sc_eq_of_group (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) :
    sc (L b c M R (k * b ^ z) r) = M * k + z
theorem GroupSC.sc_mul_base_of_group (b c M R m r d0 : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (L b c M R (m * b) (b * r + d0)) = sc (L b c M R m r) + 1
```

Every theorem with a generic `G` takes `[AddCommGroup G] [Finite G]`, except `sc_LG_empty`, which needs only `[AddCommGroup G]`. `sc_weighted`, `sc_eq_of_group` and `sc_mul_base_of_group` have no generic `G`. `Lw` and `gW` are the integer-weight language and the gcd of `M` and the weights `w a` with `a < b`, both from `GroupSC_Int`: `Lw b w M R m r = {u | ∃ n, (Σ_{d ∈ rep_b(n)} w d) ≡ R (mod M) ∧ val b u = m * n + r}`, so `R` is read modulo `M`. `Utar`, `cIdx`, `tCnt`, `LG` are as above. `sc_LG_aligned` is the aligned formula `kγ + zt` for `U ≠ ∅`, and `sc_LG_empty` gives the value 1 for `U = ∅`. `sc_LG_mul_base` is the multiplier law and `sc_LG_mul_pow` is its iterate. `sc_LG_t1`, `sc_LG_coset` and `sc_LG_singleton` are the cases where `t = 1` (a single `K`-coset, and in particular a singleton target in `H`). `sc_weighted` is the integer-weight case `G = ZMod M`, `φ(a) = w a`, `S = {R}`. Here `R` is an arbitrary integer, not only `R < M`, and only `R mod M` matters.

The types of `sc_eq_of_group` and `sc_mul_base_of_group` are definitionally equal to those of `EJC28P12.sc_eq` and `EJC28P12.sc_mul_base` (the latter stated as `EJC28P12.M2` above; `example : @GroupSC.sc_eq_of_group = @EJC28P12.sc_eq := rfl` in `GroupSC_Int`, and the analogue in `GroupSC_Iter`), but neither proof goes through the earlier proofs: both are derived from the group-valued theorems above.

**How the proof works.** Two properties of the digit count carry over. Block additivity: `Φ(a·b^s + u) = Φ(a) + Φ(u)` for `u < b^s`, using `φ 0 = 0` (`Phi_add`). Short blocks: every `h ∈ H` is `Φ(E)` for some `E < b^{|H|-1}` (`exists_Phi_eq_lt`), so for every prefix value `C` and every `h ∈ H`, every long enough length `ℓ` has a suffix value `e < b^ℓ` whose completion `D = C·b^ℓ + e` satisfies `D mod m = r` and `Φ(⌊D/m⌋) = h` (`exists_suffix_C`).
- Upper bound (`famG_upper_gen`, for `m = k·b^z` and `r < m`; no condition on `U`). It uses block additivity and `U + K = U`, not the short blocks. A prefix value `N` gets a label. If some `α < z` makes the word of length `α` and value `r mod b^α` accepted after `N`, the label is `(α, λ)` with `α` the least such length and `λ` the `K`-coset in `U` reached (`z·t` labels). Otherwise the label is `(N mod k, Φ(⌊N/k⌋) + K)` (`k·γ` labels). Equal labels give equal left quotients.
- Lower bound (`famG_lower_gen`, which also needs `Nat.Coprime k b` and `U ≠ ∅`). Every label occurs: `exists_pad` fixes the group value above the low digits, and the counting lemma `avoid` of `EJC_28_3_P12_General` chooses low digits for which no shorter word is accepted. Labels with different `α`, or one of each kind, are separated by the padded word of length `α` and value `r mod b^α` (accepted after one prefix and not after the other, via `mem_famG_P`). Labels with the same `α` and different `λ`, and pairs with different `N mod k` or different `Φ(⌊N/k⌋) + K`, are separated by a suffix with a prescribed `Φ`-value (`lam_sep` via `exists_suffix_sep`, which combines `exists_suffix_C` with a point `y ∈ U` with `y + δ ∉ U` for `δ ∈ H \ K`; `coord_eq_of_famOf_eq` via `exists_suffix_Phi` and `exists_sep_of_mk_ne`, where `gcd(k, b) = 1` forces equal `N mod k`).
- Multiplier law (`sc_LG_mul_base`). After the prefix `N`, the quotient of `mb·X_S + (br + d₀)` consists of the words `v d₀` with `v` in the quotient of `m·X_S + r` after `N`, plus the empty word when `N` is in `mb·X_S + (br + d₀)` (`qT_nil`, `mem_qT_snoc`, `qT_lift_iff`). So the new quotients are the pairs (old quotient, whether `N` is in the new set). Only the `t` old quotients of members of the new set, one for each `K`-coset in `U`, occur with both answers, and each gives one extra quotient (`qT_eq_iff_mem`, `exists_member_prefix`, `exists_bad_prefix`). Hence `+ t`.

We do not know a group-valued analogue of the perfect-power formulas, so none is stated here (`sc_LG_mul_pow` only reduces the exponent). The joint-count case is `Proofs/GroupSC_Joint.lean`. Two different nonzero digits `c₁ ≠ c₂` are counted modulo `M₁` and `M₂` (weights `phiJ` in `G = ZMod M₁ × ZMod M₂`, digit `c₁` ↦ `(1, 0)`, digit `c₂` ↦ `(0, 1)`, other digits ↦ `0`), and `XJ` is the set of `n` whose base-`b` digits contain `c₁` a number of times `≡ R₁ (mod M₁)` and `c₂` a number of times `≡ R₂ (mod M₂)`. Since `(1, 0)` and `(0, 1)` are weights, `H = G`, so `sc_LG_singleton` gives `M₁·M₂·k + z`, and each multiplier step adds 1:

```lean
def GroupSC.XJ (b c1 c2 M1 M2 R1 R2 : ℕ) : Set ℕ :=
  {n | (Nat.digits b n).count c1 % M1 = R1 % M1 ∧
        (Nat.digits b n).count c2 % M2 = R2 % M2}
def GroupSC.LJ (b c1 c2 M1 M2 R1 R2 m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XJ b c1 c2 M1 M2 R1 R2, val b w = m * n + r}
theorem GroupSC.sc_joint_of_group (b c1 c2 M1 M2 R1 R2 k z r : ℕ)
    (hb : 2 ≤ b) (hc1 : 0 < c1) (hc1b : c1 < b)
    (hc2 : 0 < c2) (hc2b : c2 < b) (hcc : c1 ≠ c2)
    (hM1 : 2 ≤ M1) (hM2 : 2 ≤ M2)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (LJ b c1 c2 M1 M2 R1 R2 (k * b ^ z) r) = M1 * M2 * k + z
theorem GroupSC.sc_joint_mul_base_of_group (b c1 c2 M1 M2 R1 R2 m r d0 : ℕ)
    (hb : 2 ≤ b) (hc1 : 0 < c1) (hc1b : c1 < b)
    (hc2 : 0 < c2) (hc2b : c2 < b) (hcc : c1 ≠ c2)
    (hM1 : 2 ≤ M1) (hM2 : 2 ≤ M2)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LJ b c1 c2 M1 M2 R1 R2 (m * b) (b * r + d0)) =
      sc (LJ b c1 c2 M1 M2 R1 R2 m r) + 1
```

`R₁` and `R₂` need not be smaller than the moduli. The permutation-automaton statement without commutativity is proved in the next subsection.

### Permutation automata

`Proofs/PermSC_*.lean` (11 modules) replace the abelian-group weights by permutations of the states, without any commutativity or freeness assumption. Let `σ` be a finite type, `δ : ℕ → Equiv.Perm σ` give the action of each letter, `c0 : σ` be the initial state and `F : Set σ` be the accepting set. The DFA reads `rep_b(n)` with its most significant digit first; the letter `0` acts as the identity (`hδ0 : δ 0 = 1`), so leading zeroes do not change the run and `run b δ 0 c0 = c0`. This is the same convention as `PermSC.run` and `PermSC.Phi`: `Phi b δ n` is the product of the digit permutations in least-significant-first order, so the high digits act first. Put `X = {n | run b δ n c0 ∈ F}`, `LP b δ c0 F m r = {w | ∃ n ∈ X, val b w = m * n + r}` and `accP b δ c0 F = accSC (LP b δ c0 F 1 0)`, where `accSC` counts the left quotients containing the empty word, equivalently the accepting states of the minimal complete DFA. Thus `sc (LP b δ c0 F 1 0)` is the state complexity of `X`, not the size of the given presenter; no minimality, reachability or transitivity assumption is imposed on that presenter. When `accP > 0` (equivalently `X ≠ ∅`), the aligned formula is

$$
\operatorname{sc}_b(kb^zX+r)=k\operatorname{sc}_b(X)+z\operatorname{acc}(X).
$$

The four main theorems are as follows. These excerpts are inside `namespace PermSC` and `open EJC28P12`, and take `σ` and its `Finite` instance implicitly; `sc`, `LP` and `accP` are used unqualified as in the modules.

```lean
variable {σ : Type*} [Finite σ]

theorem PermSC.sc_LP_aligned (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (k z r : ℕ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hacc : 0 < accP b δ c0 F) :
    sc (LP b δ c0 F (k * b ^ z) r) = k * sc (LP b δ c0 F 1 0) + z * accP b δ c0 F

theorem PermSC.sc_LP_mul_base (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (m r d0 : ℕ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LP b δ c0 F (m * b) (b * r + d0)) = sc (LP b δ c0 F m r) + accP b δ c0 F

theorem PermSC.sc_LP_mul_pow (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (m z r : ℕ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (hr : r < m * b ^ z) :
    sc (LP b δ c0 F (m * b ^ z) r) = sc (LP b δ c0 F m (r / b ^ z)) + z * accP b δ c0 F

theorem PermSC.sc_LP_coprime {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k r : ℕ) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k) (hacc : 0 < accP b δ c0 F) :
    sc (LP b δ c0 F k r) = k * sc (LP b δ c0 F 1 0)
```

The multiplier law needs neither `accP > 0` nor coprimality; its power iteration does not need `accP > 0` either. The positivity assumption in the aligned formula cannot be dropped: for `X = ∅` the left side is 1, whereas the right side is `k`.

**Relation to the group-valued theorems.** For a finite abelian group `G`, the translations `x ↦ φ a + x` are permutations. With `PermSC.transPerm φ` as the letter action and initial state `0`, `PermSC.LG_eq_LP` identifies the two languages. Under `2 ≤ b`, the additional accepting-quotient identity is `PermSC.accSC_LG_one : accSC (GroupSC.LG b φ S 1 0) = GroupSC.tCnt b φ S`, which also requires `φ 0 = 0`. Together with `PermSC.sc_LG_one` (the old `GroupSC.sc_LG_aligned` at `k = 1`, `z = 0`, `r = 0`) it gives

```lean
theorem PermSC.sc_LG_aligned_via_perm [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G)
    (k z r : ℕ) (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hU : (GroupSC.Utar b φ S).Nonempty) :
    sc (GroupSC.LG b φ S (k * b ^ z) r) =
      k * GroupSC.cIdx b φ S + z * GroupSC.tCnt b φ S

example : @PermSC.sc_LG_aligned_via_perm = @GroupSC.sc_LG_aligned := rfl
```

Here `sc_LG_aligned_via_perm` takes `[AddCommGroup G] [Finite G]`. This is a consistency derivation from the group-valued aligned theorem for `sc (LG … 1 0)`, not an independent reproof of that specialization. The general permutation-aligned formula itself is proved from `sc_LP_coprime` and `sc_LP_mul_pow`.

**How the proof works.** The formalization uses behaviors `beh s = {u | run b δ u s ∈ F}` of the presenter states instead of constructing the minimal DFA explicitly. The reachable behaviors form the Nerode state set `Cmin`; `sc (LP … 1 0) = |Cmin|` and `accP = |Acc|`, where `Acc` consists of the behaviors containing `0`. `beh_congr` makes every letter act on these behaviors, while `reach_Pgrp` uses the finite subgroup generated by the letter permutations to realize inverses by positive words.
- Block concatenation is `Phi b δ (a * b ^ s + u) = Phi b δ u * Phi b δ a` for `u < b ^ s`. The reversed multiplication order is the noncommutative counterpart of `GroupSC.Phi_add`.
- The finite permutation group has a short-word presentation: every element has a representative below `b^(|Pgrp| - 1)`. Together with the same padding argument as in the group-valued proof, this gives suffixes that prescribe the completing permutation.
- For `gcd(k,b) = 1`, a prefix quotient is determined by `(N mod k, beh (run (N/k) c0))`. Every such label has a representative, and distinct labels have separating suffixes. Distinct residues use an accepting state and coprimality; distinct behaviors use their defining distinguishing integer and a prescribed-permutation suffix. Hence `sc (LP k r) = k * sc (LP … 1 0)`.
- The exact quotient identity for multiplication by `b` writes a new quotient as an old quotient together with the bit saying whether the prefix belongs to the new language. Only the accepting old quotients split, and each splits into two, giving the `+ accP` law. Iteration and `r / b^z < k` then give the aligned formula.

**Prior special cases.** The result is not claimed to be the first formula in every special case. For `X = ℕ` and `r = 0`, it reduces to Alexeev's 2004 formula `sc_b(mℕ) = k + z` when `m = k b^z` and `gcd(k,b) = 1` (Theorem 1 of *Minimal DFA for testing divisibility*, J. Comput. Syst. Sci. 69(2) (2004), 235–243; arXiv:cs/0309052; Corollary 5 there is the prime-power-base case). For the Thue–Morse set in base 2, the two-state permutation DFA has one accepting state, and the formula gives `2k + z`, the base-2 case of Corollary 52 of Charlier, Cisternino and Massuir, *Minimal automaton for multiplying and translating the Thue–Morse set* (Electron. J. Combin. 28(3), 2021, #P3.12; arXiv:1910.08543). Their result also covers bases `2^p`, where the formula is `2k + ⌈z/p⌉` for `m = k·2^z` with `k` odd. The general finite-permutation statement, including noncommuting letters and arbitrary nonempty target sets, is the part proved here. A literature check found no earlier general theorem; this is a search result, not a priority guarantee.

## CM 33(2) P5: Dyck factors of the paperfolding sequence

A Dyck word over {0,1} reads 0 as a left and 1 as a right parenthesis. Mol, Rampersad and Shallit close their paper ([Commun. Math. 33(2) (2025), Paper no. 5](https://doi.org/10.46298/cm.12695), arXiv:2301.06145) with Conjecture 6.5:

> The paperfolding sequence has a Dyck factor of length n iff n is of the form 2^k − 2^i for 0 ≤ i < k.

The paper does not fix which of the two complementary 0/1 versions of the regular paperfolding sequence is meant. For n = 2^k(2m+1) let p_n = m mod 2; this is [A014707](https://oeis.org/A014707), and its complement is [A014577](https://oeis.org/A014577). We prove that **for A014707 the nonempty Dyck factors have exactly the lengths 2^k − 2^i with 1 ≤ i < k**. As written, with 0 ≤ i < k, the statement is false in either convention: 1 = 2^1 − 2^0 is the length of no Dyck word. For A014577 the factor 0010011101 at positions 11 to 20 is a Dyck word of length 10, which is not of the form 2^k − 2^i.

```lean
def PFDyck.pf (n : ℕ) : Bool := go n n
theorem PFDyck.pf_spec (k m : ℕ) : pf (2 ^ k * (2 * m + 1)) = (m % 2 == 1)
def PFDyck.fac (i n : ℕ) : List Bool := (List.range n).map fun j => pf (i + 1 + j)
def PFDyck.IsDyck (l : List Bool) : Prop :=
  l.count true = l.count false ∧ ∀ k ≤ l.length, (l.take k).count true ≤ (l.take k).count false

theorem PFDyck.dyck_length_iff (n : ℕ) (hn : 0 < n) :
    (∃ i, IsDyck (fac i n)) ↔ ∃ k i, 1 ≤ i ∧ i < k ∧ n = 2 ^ k - 2 ^ i
theorem PFDyck.literal_false :
    ¬ ∀ n, (∃ i, IsDyck (fac i n)) ↔ ∃ k i, i < k ∧ n = 2 ^ k - 2 ^ i
theorem PFDyck.literal_false_complement :
    ¬ ∀ n, (∃ i, IsDyck ((fac i n).map not)) ↔ ∃ k i, i < k ∧ n = 2 ^ k - 2 ^ i
theorem PFDyck.complement_ten :
    IsDyck ((fac 10 10).map not) ∧ ¬ ∃ k i, i < k ∧ 10 = 2 ^ k - 2 ^ i
```

For A014577 we also determine the full set of lengths (`Proofs/CM_33_2_P5_Complement.lean`): **the nonempty Dyck factors of A014577 have exactly the lengths n whose binary expansion is 1^α(01)^j0^β with α, β ≥ 1 and j ≥ 0**, that is n = 2^β((2^α − 1)4^j + (4^j − 1)/3). The values up to 40 are 2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 26, 28, 30, 32, 40.

```lean
theorem PFDyck.complement_length_iff (n : ℕ) (hn : 0 < n) :
    (∃ i, IsDyck ((fac i n).map not)) ↔
      ∃ α β j, 1 ≤ α ∧ 1 ≤ β ∧ n = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3)
```

**How the proof works.** Let B(t) be the number of 0's minus the number of 1's among p_1, …, p_t. The factor p_{a+1} … p_{a+n} is a Dyck word iff B(a+n) = B(a) and B stays ≥ B(a) on [a, a+n].
- B(2u+e) = B(u) + [e ≠ u mod 2], so B(t) is the number of runs in the binary expansion of t. Hence B(t) ≥ 1 for t ≥ 1, B(t) = 1 exactly at t = 2^a − 1, and B(x) = 1 + B(2^{b+1} − 1 − x) on [2^b, 2^{b+1}).
- Lengths 2^k − 2^i occur between the endpoints a = 2^i − 1 and a + n = 2^k − 1.
- Conversely, induct on h = B(a). If h = 1 both ends are of the form 2^a − 1. If h ≥ 2 the interval cannot contain 2^{b+1} − 1, so it lies in one block [2^b, 2^{b+1}). Reflecting it there gives an interval of the same length at level h − 1.

For A014577 the balance is the negative of B, so a Dyck factor is an interval [a, a+n] on which B stays ≤ B(a) and returns to B(a) at a+n. Reflecting inside blocks keeps such an interval of the same length until its two ends have different bit lengths k − 1 and k. There it splits at 2^{k−1} − 1 into u = 2^{k−1} − 1 − a and v = a + n − 2^{k−1}, rewritten as two "records" (numbers whose run count exceeds that of every smaller number) whose run counts differ by one, with n = u + v + 1. Records are exactly 0, the numbers A_p = ⌊2^{p+1}/3⌋ (binary 1010…) and certain differences A_p − E_m (`rec_iff_good`), and a four-case computation of u + v + 1 gives exactly the shapes 1^α(01)^j0^β. Conversely, every shape is realised by an explicit pair of records.

### Nesting depth

The nesting depth of a Dyck word is the largest number of parentheses open at the same time. For the factor p_{a+1} … p_{a+n} it is max_{0 ≤ j ≤ n} |B(a+j) − B(a)|. Let nest(n) be the largest nesting depth of a Dyck factor of length n, taken over A014707 and A014577 together. We prove (`Proofs/CM_33_2_P5_Depth.lean`, `Proofs/CM_33_2_P5_Upper.lean`) that **nest(n) = ⌊log₂ n⌋ for every n > 0 that is the length of a Dyck factor of either sequence**. Each sequence also attains ⌊log₂ n⌋ on its own at every length it has: A014707 at the factor starting after a = 2^i − 1 for n = 2^k − 2^i, and A014577 at a factor described below. The paper does not consider nesting depth. Its Theorem 4.1 shows that Walnut can decide such questions for a fixed automatic sequence, but we found no formula for the paperfolding sequence in the literature.

```lean
def PFDyck.winMax (a : ℕ) : ℕ → ℤ
  | 0 => bal a
  | n + 1 => max (winMax a n) (bal (a + n + 1))
def PFDyck.winMin (a : ℕ) : ℕ → ℤ
  | 0 => bal a
  | n + 1 => min (winMin a n) (bal (a + n + 1))
def PFDyck.depth (a n : ℕ) : ℤ := winMax a n - winMin a n
def PFDyck.Nest (n : ℕ) (d : ℤ) : Prop :=
  (∀ a, (IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) → depth a n ≤ d) ∧
  ∃ a, (IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) ∧ depth a n = d

theorem PFDyck.depth_eq_max_abs (a n : ℕ) (h : IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) :
    (∀ j ≤ n, |(runCount (a + j) : ℤ) - runCount a| ≤ depth a n) ∧
      ∃ j ≤ n, |(runCount (a + j) : ℤ) - runCount a| = depth a n
theorem PFDyck.depth_le_log (a n : ℕ) (hn : 2 ≤ n)
    (h : IsDyck (fac a n) ∨ IsDyck ((fac a n).map not)) :
    depth a n ≤ (Nat.log 2 n : ℤ)
theorem PFDyck.nest_lower (k i : ℕ) (hi : 1 ≤ i) (hik : i < k) :
    Nest (2 ^ k - 2 ^ i) (Nat.log 2 (2 ^ k - 2 ^ i))
theorem PFDyck.upper_witness (n : ℕ) (hn : 0 < n) (h : ∃ i, IsDyck ((fac i n).map not)) :
    ∃ a, IsDyck ((fac a n).map not) ∧ depth a n = (Nat.log 2 n : ℤ)
theorem PFDyck.nest_main (n : ℕ) (hn : 0 < n)
    (h : (∃ i, IsDyck (fac i n)) ∨ ∃ i, IsDyck ((fac i n).map not)) :
    Nest n (Nat.log 2 n)
```

Here `bal t` is B(t), `runCount t` is the number of runs in the binary expansion of t, and the two are equal. `depth` is the range of B over the window; `depth_eq_max_abs` shows that on a Dyck window this is max_j |B(a+j) − B(a)|.

**How the proof works.** Let b be the bit length of n, so 2^{b−1} ≤ n < 2^b.
- Upper bound. For u < 2^c, R(2^c q + u) = R(q) + R(u) + [q odd] if u < 2^{c−1} and R(q) + R(u) − [q odd] otherwise, so R has a unique minimum and a unique maximum on each block [2^c q, 2^c (q+1)). A lower-type (A014707) window of length n never crosses a multiple of 2^b, so it lies in one block and its depth is at most b − 1. Since n < 2^b, an upper-type (A014577) window crosses at most one multiple of 2^b, and a case analysis on the two sides gives the same bound.
- A014707 attains the bound at a = 2^i − 1: on [2^i − 1, 2^k − 1], B starts and ends at 1 and reaches k.
- A014577: the proof of `complement_length_iff` writes every Dyck factor length as n = u + v + 1 for records u, v with R(u) = R(v) + 1. The window starting at a = 2^{c+1} − 1 − u, where 2^c > u, v, is an upper-type Dyck factor of depth R(u). The record bounds give n < 2^{R(u)+1}, and the upper bound gives R(u) ≤ ⌊log₂ n⌋, so R(u) = ⌊log₂ n⌋. This uses no explicit formula for the witness.

## Involve 12(7): hyper-Zeckendorf representations

Ball, Chaiser, Dustin, Edgar and Lagarde ([Involve 12(7) (2019), 1241–1260](https://doi.org/10.2140/involve.2019.12.1241), §4) write n ⊙ m for the digitwise sum, without carrying, of the Zeckendorf representations of n and m. They set Hz(n) = {l ⊙ (n − l) : 0 ≤ l ≤ n} and hz(n) = |Hz(n)|, and list hz in rows: row y (starting from y = 0) holds hz(n) for f_{y+1} ≤ n < f_{y+2}, where f_1 = 1, f_2 = 2, f_i = f_{i−1} + f_{i−2}. T(y, ℓ) is the ℓ-th entry of row y. Conjecture 4.3 reads:

> (1) For all n ≥ 1, we have T(n, 1) = T(n, f_n).
> (2) For all n and ℓ with T(n, ℓ) defined, we have T(n, ℓ) + T(n+1, ℓ) = T(n+3, ℓ).

We prove both parts. Mathlib's `Nat.zeckendorf n` lists indices i ≥ 2 with n = Σ fib i, so the paper's f_i is `fib (i + 1)`, and a digit vector with digits 0, 1, 2 is a multiset of indices.

```lean
def HyperZeck.odot (l m : ℕ) : Multiset ℕ := (zeckendorf l : Multiset ℕ) + (zeckendorf m : Multiset ℕ)
def HyperZeck.Hz (n : ℕ) : Finset (Multiset ℕ) := (Finset.range (n + 1)).image fun l => odot l (n - l)
def HyperZeck.hz (n : ℕ) : ℕ := (Hz n).card
def HyperZeck.f (i : ℕ) : ℕ := fib (i + 1)
def HyperZeck.T (y ℓ : ℕ) : ℕ := hz (f (y + 1) + ℓ - 1)
def HyperZeck.Admissible (L : Multiset ℕ) : Prop :=
  (∀ i ∈ L, 2 ≤ i) ∧ (∀ i, L.count i ≤ 2) ∧
    ∀ i, L.count i = 2 → L.count (i + 1) = 0 ∧ L.count (i - 1) = 0

theorem HyperZeck.mem_Hz_iff (n : ℕ) (L : Multiset ℕ) :
    L ∈ Hz n ↔ Admissible L ∧ (L.map fib).sum = n
theorem HyperZeck.conjecture43_1 : ∀ n, 1 ≤ n → T n 1 = T n (f n)
theorem HyperZeck.conjecture43_2 :
    ∀ n ℓ, 1 ≤ ℓ → ℓ ≤ f n → T n ℓ + T (n + 1) ℓ = T (n + 3) ℓ
```

(`conjecture43_1` and `conjecture43_2` are stated in the file as `Conjecture43_1` and `Conjecture43_2`, which unfold to the displayed propositions.)

**How the proof works.** `mem_Hz_iff` says that Hz(n) is the set of digit vectors with digits 0, 1, 2 in which every digit 2 has a 0 on each side, of value n. Let E_p(n) and B_p(n) count the vectors of value n supported on positions below p, without and with a constraint on the top digit. They satisfy two recursions proved by explicit bijections, agree with hz below a Fibonacci threshold, and vanish above explicit Fibonacci bounds. Splitting by the top digit gives a window identity that is part (2). For part (1), a_m = hz(f_m − 1) and b_m = hz(f_{m−1}) both satisfy x_m = x_{m−2} + x_{m−3}, and they agree for m = 2, …, 6 (checked with `decide +kernel`).

### Conjecture 4.4

For L ∈ Hz(n) the paper sets S(L) = {ℓ : ℓ ⊙ (n − ℓ) = L}, writes x ⪯_z y when every Zeckendorf digit of x is at most the corresponding digit of y, and puts [a, b]_z = {x : a ⪯_z x ⪯_z b}. Conjecture 4.4 reads:

> Let n be a natural number and L ∈ Hz(n). Then there exist integers a_1, …, a_j and b_1, …, b_j such that S(L) = ⋃_{i=1}^{j} [a_i, b_i]_z and the union is disjoint.

The paper then asks how many intervals the union needs and what the minimal and maximal elements of each interval are. As written the conjecture holds trivially, because [x, x]_z = {x}. If every interval must have two distinct endpoints it fails at n = 3, L = 1 ⊙ 2: there S(L) = {1, 2}, and 1 and 2 are incomparable. We prove the form the authors ask about. The maximal dominance intervals contained in S(L) partition S(L). There are 2^e(L) of them with 2^s(L) elements each, where e(L) and s(L) count the maximal runs of digits 1 in L of length at least 2 and of length 1. Each interval runs from an element a with digit 0 at every short-run position up to a plus the Fibonacci numbers at those positions. The paper writes S(L) ⊂ {1, …, n}, but its Figure 9 lists 0 ∈ S(L), so ℓ ranges over 0, …, n.

```lean
def HyperZeck.Dom (x y : ℕ) : Prop := zeckendorf x ⊆ zeckendorf y
def HyperZeck.DomInt (a b : ℕ) : Set ℕ := {x | Dom a x ∧ Dom x b}
def HyperZeck.S (n : ℕ) (L : Multiset ℕ) : Set ℕ := {l | l ≤ n ∧ odot l (n - l) = L}
def HyperZeck.IsMaxInt (n : ℕ) (L : Multiset ℕ) (I : Set ℕ) : Prop :=
  (∃ a b, Dom a b ∧ I = DomInt a b) ∧ I ⊆ S n L ∧
    ∀ a b, Dom a b → I ⊆ DomInt a b → DomInt a b ⊆ S n L → DomInt a b = I
def HyperZeck.longRuns (L : Multiset ℕ) : ℕ :=
  (L.toFinset.filter fun i => L.count i = 1 ∧ L.count (i + 1) = 1 ∧ L.count (i - 1) ≠ 1).card
def HyperZeck.shortPos (L : Multiset ℕ) : Finset ℕ :=
  L.toFinset.filter fun i => L.count i = 1 ∧ L.count (i + 1) ≠ 1 ∧ L.count (i - 1) ≠ 1
def HyperZeck.shortRuns (L : Multiset ℕ) : ℕ := (shortPos L).card

theorem HyperZeck.conjecture44 : Conjecture44
theorem HyperZeck.not_conjecture44_proper : ¬ Conjecture44Proper
theorem HyperZeck.maxInt_partition (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) :
    (∀ x ∈ S n L, ∃ I, IsMaxInt n L I ∧ x ∈ I) ∧
      (∀ I J, IsMaxInt n L I → IsMaxInt n L J → (I ∩ J).Nonempty → I = J) ∧
      {I | IsMaxInt n L I}.ncard = 2 ^ longRuns L ∧
      ∀ I, IsMaxInt n L I → I.ncard = 2 ^ shortRuns L
theorem HyperZeck.isMaxInt_iff (n : ℕ) (L : Multiset ℕ) (hL : L ∈ Hz n) (I : Set ℕ) :
    IsMaxInt n L I ↔
      ∃ a ∈ S n L, Disjoint (zeckendorf a).toFinset (shortPos L) ∧
        I = DomInt a (a + ∑ i ∈ shortPos L, fib i)
```

`Conjecture44` is the displayed statement with endpoints indexed by `Fin j`. `Conjecture44Proper` also requires `Dom (a i) (b i) ∧ a i ≠ b i` for every i. Zeckendorf lists have no repeated index, so digitwise dominance is inclusion of index lists. A long run is counted at its first index.

**How the proof works.** Take x ∈ S(L). Its Zeckendorf digits are 1 at the doubled positions of L and 0 off the support of L, and they alternate along each maximal run of 1s of L. Conversely, every choice of one phase per run gives an element of S(L) (`mem_S_iff_choice`). Between two elements of S(L), dominance is inclusion of supports (`dom_zval_iff`). Fixing the phases of the long runs and letting the short runs vary gives a box of 2^s elements (`phaseBox`). Two boxes with different long-run phases have complementary alternations on some long run, so their elements are incomparable. Hence the boxes are exactly the maximal intervals, and there are 2^e of them (`maxInt_num`, `maxInt_size`).

## TCS 918: closed c-factorization of the m-bonacci words

For m ≥ 2 let φ_m be the morphism 0 ↦ 01, 1 ↦ 02, …, m−2 ↦ 0(m−1), m−1 ↦ 0 on {0, …, m−1}, let h_n = φ_m^n(0), and let h_ω be the fixed point of φ_m starting with 0. Jahannia, Mohammad-noori, Rampersad and Stipulanti ([Theoret. Comput. Sci. 918 (2022), 32–47](https://doi.org/10.1016/j.tcs.2022.03.019), §7) state:

> Problem 52. Let c(h_ω) = (c_0, c_1, c_2, …) be the closed c-factorization of the m-bonacci word. For all m ≥ 3 and n ≥ 2m − 1, we conjecture that |c_i| = |h^m_{i−m+1}|.

We read the condition as i ≥ 2m − 1. The paper does not define the closed c-factorization formally. We derive it from Crochemore's c-factorization in the same way the paper derives the closed z-factorization from the z-factorization: c_i is the longest prefix of the remaining suffix that is closed and occurs at an earlier position (overlaps allowed), and a single letter if no nonempty prefix qualifies. A word is closed if it is a single letter or has a nonempty border that occurs in it exactly twice (paper, §2).

We prove the conjecture, and more. For m ≥ 3 the closed c-factorization equals the c-factorization, and both are explicit: c_0 = 0; for 1 ≤ j ≤ m − 1, c_{2j−1} = j and c_{2j} = h_{j−1}⋯h_0; for i ≥ 2m − 1, c_i is the reversal of h_{i−m+1}. The threshold is sharp: |c_{2m−2}| = |h_{m−1}| − 1. The Lean file encodes the infinite word letter by letter and a factorization by its boundary positions P 0 = 0 < P 1 < ⋯, so that c_i = h_ω[P i, P (i+1)).

```lean
def phi (m : ℕ) (a : ℕ) : List ℕ := if a + 1 < m then [0, a + 1] else [0]
def subst (m : ℕ) (w : List ℕ) : List ℕ := w.flatMap (phi m)
def h (m : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => subst m (h m n)
def hw (m : ℕ) (i : ℕ) : ℕ := (h m (i + 1)).getD i 0
def fac (m : ℕ) (j L : ℕ) : List ℕ := (List.range L).map (fun t => hw m (j + t))
def occ (x w : List ℕ) : ℕ :=
  ((List.range (w.length + 1)).filter (fun j => (w.drop j).take x.length = x ∧ x.length + j ≤ w.length)).length
def IsClosed (w : List ℕ) : Prop :=
  w.length = 1 ∨ ∃ x : List ℕ, x ≠ [] ∧ x <+: w ∧ x <:+ w ∧ occ x w = 2
def Earlier (m p L : ℕ) : Prop := ∃ j < p, fac m j L = fac m p L
def CStep (m p L : ℕ) : Prop :=
  0 < L ∧ (Earlier m p L ∨ (L = 1 ∧ ¬ Earlier m p 1)) ∧ ¬ Earlier m p (L + 1)
def ClosedCStep (m p L : ℕ) : Prop :=
  0 < L ∧ ((Earlier m p L ∧ IsClosed (fac m p L)) ∨ (L = 1 ∧ ∀ L', 0 < L' → ¬ (Earlier m p L' ∧ IsClosed (fac m p L')))) ∧
    ∀ L', L < L' → ¬ (Earlier m p L' ∧ IsClosed (fac m p L'))
def IsCFact (m : ℕ) (P : ℕ → ℕ) : Prop := P 0 = 0 ∧ ∀ i, P i < P (i + 1) ∧ CStep m (P i) (P (i + 1) - P i)
def IsClosedCFact (m : ℕ) (P : ℕ → ℕ) : Prop := P 0 = 0 ∧ ∀ i, P i < P (i + 1) ∧ ClosedCStep m (P i) (P (i + 1) - P i)

theorem problem52_exists (m : ℕ) (hm : 3 ≤ m) : ∃ P, IsClosedCFact m P
theorem problem52 (m : ℕ) (hm : 3 ≤ m) (P : ℕ → ℕ) (hP : IsClosedCFact m P) (i : ℕ) (hi : 2 * m - 1 ≤ i) :
    P (i + 1) - P i = (h m (i - m + 1)).length
theorem closed_eq_ordinary (m : ℕ) (hm : 3 ≤ m) (P : ℕ → ℕ) : IsClosedCFact m P ↔ IsCFact m P
theorem problem52_sharp (m : ℕ) (hm : 3 ≤ m) (P : ℕ → ℕ) (hP : IsClosedCFact m P) :
    P (2 * m - 1) - P (2 * m - 2) + 1 = (h m (m - 1)).length
```

All names are in the namespace `MBonacciCC`. Here `hw m i` is the letter h_ω[i], `fac m j L` is the factor of length L at position j, `occ x w` counts occurrences with overlaps, and `Earlier m p L` says that the factor of length L at p also occurs at some position j < p.

**How the proof works.** Write U m n = h_{n−1}⋯h_0 (the palindromic prefix u_{n+1} of the paper). Then U m (n+1) = φ_m(U m n)0 is a palindrome, U m (n+1) = U m n · reverse(h_n), and U m n followed by the letter n mod m is a prefix of h_ω. The key lemma (`Lstar`) says that (k mod m) followed by h_{k−1} without its last letter is not a factor of U m k. Its proof is an induction on k that cancels φ_m inside φ_m(w)0: every image block starts with the only 0 it contains, so block boundaries are determined (`desubst_infix_core`). This lemma and its reversal give the upper bound at every step of the explicit factorization; the lower bounds are earlier occurrences inside U m k. Each factor is closed: U m j = U m (j−1)·(j−1)·U m (j−1) for j ≤ m − 1, and for t ≥ m the border x_t of h_t with x_m = U m (m−1) and x_{t+1} = φ_m(x_t) occurs in h_t only as a prefix and a suffix (`Cstar`, again by desubstitution). Since the earlier-occurrence condition is closed under taking prefixes, both factorizations are determined step by step, and they coincide with the explicit one.

### The Fibonacci word (m = 2)

For m = 2 the closed c-factorization of the Fibonacci word differs from the c-factorization, and it also depends on whether the earlier occurrence may overlap the current factor. `Proofs/FibClosedC.lean` determines it under both readings. Write F_n = `Nat.fib n` (F_1 = F_2 = 1). Under both readings the first boundaries are 0, 1, 2, 3, 6, 11, 16, and for k ≥ 3 the boundary P(2k) is F_{2k+1} + F_{2k−1} − 2. With overlaps allowed (`Earlier` above), P(2k+1) = P(2k) + 2F_{2k}. Without overlaps (`EarlierNO`: the earlier occurrence must end by position p), P(2k+1) = P(2k) + F_{2k+1}. Each statement says that the factorization exists and is unique.

```lean
def EarlierNO (m p L : ℕ) : Prop := ∃ j, j + L ≤ p ∧ fac m j L = fac m p L
def ClosedCStepNO (m p L : ℕ) : Prop :=
  0 < L ∧ ((EarlierNO m p L ∧ IsClosed (fac m p L)) ∨
    (L = 1 ∧ ∀ L', 0 < L' → ¬ (EarlierNO m p L' ∧ IsClosed (fac m p L')))) ∧
    ∀ L', L < L' → ¬ (EarlierNO m p L' ∧ IsClosed (fac m p L'))
def IsClosedCFactNO (m : ℕ) (P : ℕ → ℕ) : Prop := P 0 = 0 ∧ ∀ i,
  P i < P (i + 1) ∧ ClosedCStepNO m (P i) (P (i + 1) - P i)

def PA (i : ℕ) : ℕ :=
  if i < 7 then [0, 1, 2, 3, 6, 11, 16].getD i 0
  else if i % 2 = 0 then Nat.fib (i + 1) + Nat.fib (i - 1) - 2
  else Nat.fib (i + 1) + Nat.fib i - 2
def PB (i : ℕ) : ℕ :=
  if i < 7 then [0, 1, 2, 3, 6, 11, 16].getD i 0
  else if i % 2 = 0 then Nat.fib (i + 1) + Nat.fib (i - 1) - 2
  else 2 * Nat.fib (i - 1) + 3 * Nat.fib (i - 2) - 2

theorem thmA (P : ℕ → ℕ) : IsClosedCFact 2 P ↔ P = PA
theorem thmB (P : ℕ → ℕ) : IsClosedCFactNO 2 P ↔ P = PB
```

**How the proof works.** Let r_n be the reversal of h_n, so r_{n+2} = r_n r_{n+1}. Mathlib's Fine–Wilf lemma gives that r_n has least period F_{n+1} (`FibClosedC_Period`). The finite identity U_{2m+N} = U_{2m} ψ^m(U_N), with ψ(0) = 010 and ψ(1) = 10, cuts the Fibonacci word after its prefix U_{2m} into blocks r_{2m} and r_{2m−1}. Together with the least period this gives every occurrence of r_{2m}: the position F_{2m+1} − 2, every r_{2m}-block start, and offset F_{2m+1} inside every r_{2m}-block followed by an r_{2m−1}-block (`occ_iff_3_1` in `FibClosedC_Occ`). A factor of length L ≥ 2 is closed exactly when some prefix of length l returns for the first time at L − l (`closed_return`, `closed_of_return` in `FibClosedC_Frame`). At the three kinds of boundaries for k ≥ 3 these two facts decide which longer prefixes have an earlier occurrence and which are closed (`stepA_even`, `stepA_odd`, `stepB_even`, `stepB_odd` in `FibClosedC_Steps`). The first six steps are checked by `decide` on the first 34 letters.

## Lipka-Ulas (arXiv:2109.15243v1): a Fibonacci-type sequence with Prouhet-Thue-Morse coefficients

E. Lipka and M. Ulas, *A Fibonacci type sequence with Prouhet-Thue-Morse coefficients* (arXiv:2109.15243v1, 2021). The journal version appeared as J. Difference Equ. Appl. 28(5) (2022), 695-715. The journal text was not checked here: the arXiv copy is v1 only, and it predates submission and review, so the statements below are about the v1 numbering 5.2, 5.5 and 5.6 only. No claim is made about the journal version.

The sequence is defined by $t_n = (-1)^{s_2(n)}$, where $s_2(n)$ is the sum of the binary digits of $n$, and by $h_0 = 0$, $h_1 = 1$, $h_n = t_n h_{n-1} + h_{n-2}$. In Lean (`namespace LU2109`):

```lean
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum
def t (n : ℕ) : ℤ := (-1 : ℤ) ^ s2 n
def h : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => t (n + 2) * h (n + 1) + h n
```

What is formalized here:

- The corrected congruence C: for $e \ge 2$ and $a = 2^e - 3$, $h_{2a} \equiv 0 \pmod{h_a}$ if $e$ is even and $h_{2a} \equiv -2 \pmod{h_a}$ if $e$ is odd (`LU2109.corrected_C`, also stated as `LU2109.corrected_C_stmt`).
- The first congruence of Conjecture 5.2 in v1, $h_{2(2^{2n}-3)} \equiv 0 \pmod{h_{2^{2n}-3}}$ for $n \ge 1$ (`LU2109.conjecture_5_2_first`). This is the even case $e = 2n$ of the corrected congruence.
- A counterexample to the second congruence of Conjecture 5.2 as printed in v1: at $n = 2$ it would require $h_{10} \equiv -2 \pmod{h_{29}}$, that is $-5 \equiv -2 \pmod{-45}$, which is false (`LU2109.conjecture_5_2_second_counterexample`).
- A counterexample to the pointwise lower bound part of Conjecture 5.6 in v1: at $(k,i,n) = (0,0,2)$ the claimed inequality $(2/7)|h_2| \le |h_3|$ reads $2/7 \le 0$ (`LU2109.B_pointwise_counterexample`).

Conjecture 5.5 and Conjecture 5.6 (v1) are treated in the two subsections below. The counterexamples above refute only the printed second congruence of 5.2 at $n = 2$ and the pointwise bound at $(0, 0, 2)$; no claim is made about the journal version.

Lean statements (excerpts; `h` is the definition above):

```lean
theorem LU2109.corrected_C {e : ℕ} (he : 2 ≤ e) :
    h (2 * (2 ^ e - 3)) ≡ if Even e then 0 else -2 [ZMOD h (2 ^ e - 3)]

theorem LU2109.conjecture_5_2_first {n : ℕ} (hn : 1 ≤ n) :
    h (2 * (2 ^ (2 * n) - 3)) ≡ 0 [ZMOD h (2 ^ (2 * n) - 3)]

theorem LU2109.conjecture_5_2_second_counterexample :
    ¬ (h (2 * (2 ^ (2 * 2 - 1) - 3)) ≡ -2 [ZMOD h (2 ^ (2 * 2 + 1) - 3)])

theorem LU2109.B_pointwise_counterexample :
    ¬ ((2 / 7 : ℚ) * |h (2 ^ 0 * 2 + 0)| ≤ |h (2 ^ 0 * 2 + 0 + 1)])
```

**How the proof works.** The signs satisfy $t_{2n} = t_n$ and $t_{2n+1} = -t_n$, so the upper half of a block of length $2^e$ is obtained from the lower half by conjugation with $D = \mathrm{diag}(1,-1)$ up to a sign $(-1)^k$. Writing $U_e$ for the descending product $M(t_{2^e-1}) \cdots M(t_0)$ with $M(x)$ the $2 \times 2$ matrix with rows $(x, 1)$ and $(1, 0)$, this gives $U_{e+1} = D U_e D U_e$ and $\det U_e = 1$ for $e \ge 1$. The entries needed for $h_{2^e-3}$ and $h_{2(2^e-3)}$ are the $(0,0)$ entries of explicit blocks $W_e$ and $V_e$; for $W_e$ one cancels the first two and the last two factors of $U_e$, and for $V_e$ the first five factors $L_e$ and the last two factors of $U_{e+1}$, using explicit inverses of these short products; this writes them as $A_e U_e C$ and $L_e^{-1} (D U_e D U_e) C$, whose $(0,0)$ entries are the polynomials $H$ and $K$ in the four entries of $U_e$. Those entries are kept as values of the polynomials $H_{even}, K_{even}, H_{odd}, K_{odd}$ in `MvPolynomial (Fin 4) ℤ` evaluated at the entries of $U_e$. The ring identities $K_{even} = (p-s) H_{even}$ and $K_{odd} + 2 = (s-p) H_{odd} - 2\Delta$, with $\Delta = ps - qr - 1$, then give $h_{2a} \equiv 0$ in the even case and, using $\det U_e = 1$ (that is, $\Delta = 0$ at the entries), $h_{2a} \equiv -2$ in the odd case. The two counterexamples are finite evaluations of the recurrence at $n \le 29$, closed by `norm_num`.

### Conjecture 5.5: a(n) is 2-automatic

With $a(n) = \lfloor |h_n|/|h_{n-1}| \rfloor$, Conjecture 5.5 in v1 reads: "The sequence $(a(n))_{n\in\mathbb N}$ is 2-automatic." As printed, $a$ is undefined at $n = 0, 1, 4$ ($h_{-1}$ does not exist and $h_0 = h_3 = 0$). The Lean definition divides the absolute values as natural numbers, which gives the value 0 there; changing finitely many terms does not affect 2-automaticity. The conjecture is proved in the form "the 2-kernel is finite" (Allouche and Shallit, *Automatic Sequences*, Theorem 6.6.2):

```lean
def LU2109.a55 (n : ℕ) : ℕ := (h n).natAbs / (h (n - 1)).natAbs

theorem LU2109.conjecture_5_5 :
    Set.Finite {f : ℕ → ℕ | ∃ e c : ℕ, c < 2 ^ e ∧ f = fun n => a55 (2 ^ e * n + c)}
```

Files: `Proofs/LU55_Kernel.lean`, `LU55_Signs.lean`, `LU55_Blocks.lean`, `LU55_Automaton.lean`, `LU55_Main.lean`, and the axiom check `Proofs/Check/LU55.lean`. They import `LU2109_Defs` and `LU2109_Bridge` above unchanged.

**How the proof works.** For $k \ge 3$ put $z_k = h_{2k-1}/h_{2k-2}$. The identity $h_{2n+1} = t_{2n+1} h_{2n-2}$ ($n \ge 2$) gives $z_{k+1} = -1/(z_k + t_k)$, $a(2k) = \lfloor |t_k + 1/z_k| \rfloor$ and $a(2k+1) = \lfloor |z_{k+1}| \rfloor$. Because $t_{32k+j} = t_k t_j$ for $j < 32$, the value $z_{32k+s}$ is the image of $w_k = z_{32k}$ under a fixed Möbius map that depends only on $s$ and $t_k$, and $w_{k+1} = F_{t_k}(w_k)$ with $F_{\pm 1}$ the matrices with rows $(793, \pm 2673)$ and $(\pm 2673, 9010)$. Both maps send each of the rational intervals $J_{+1} = [2761999069/9310000000,\ 18622006277/62770000000]$ and $J_{-1} = -J_{+1}$ into $J_{t_k}$, and $z_{32} = 1880/6337 \in J_{+1}$, so every $w_k$ lies in $J_{t_{k-1}}$. A certificate of 132 exact inequalities between fractions, checked over $\mathbb Z$ by `decide +kernel`, shows that the floors are constant on every image interval. Hence for $n \ge 64$ the value $a(n)$ depends only on $n \bmod 64$ and on the sign $t_{K-1} t_K$ with $K = \lfloor n/64 \rfloor$; the first 64 values are computed directly. So $a$ is the output of a finite automaton that reads $n$ from the least significant bit, and a general lemma (`LU55_Kernel`) shows that such output sequences have finite 2-kernel. `LU55_Signs` uses one `set_option maxRecDepth 100000` (for the exact value of $z_{32}$); there is no `sorry`, `native_decide` or custom `axiom`.

### Conjecture 5.6: global lower bound, listed pointwise bounds and liminf refutations

Conjecture 5.6 in v1 has three parts: (1) $|h_n| \ge \frac27 |h_{n-1}|$ for all $n \ge 4$; (2) for every $k \in \mathbb N$ and $i \in \{0, \dots, 2^k - 1\}$ a constant $C_{k,i} \in \mathbb Q$ with $|h_{2^k n + i + 1}| \ge C_{k,i} |h_{2^k n + i}|$ for all $n \in \mathbb N$, with listed values $C_{0,0} = C_{1,0} = 2/7$, $C_{2,0} = C_{3,0} = 2/3$, $C_{4,0} = C_{5,0} = 64/83$, $C_{6,0} = C_{7,0} = 52071130/67519091$; and (3) for every $k \in \mathbb N_+$, $\liminf_{n \to \infty} |h_{2^k n + i + 1}| / |h_{2^k n + i}| = C_{k,i}$.

What is formalized here (`namespace LU2109`, files `Proofs/LU56_Bounds.lean`, `Proofs/LU56_Main.lean`, axiom check `Proofs/Check/LU56.lean`, importing `LU2109_Defs`, `LU55_Signs` and `LU55_Blocks` unchanged):

- Part 1 holds for all $n \ge 4$ (`LU2109.conjecture_5_6_global_lower`), with equality if and only if $n = 15$ (`LU2109.conjecture_5_6_global_lower_eq_iff`, where $|h_{15}|/|h_{14}| = 2/7$).
- Part 2 fails at $(k, i, n) = (0, 0, 2)$ (`LU2109.B_pointwise_counterexample` above) and at $(1, 0, 1)$ (`LU2109.conjecture_5_6_pointwise_k1_false`), where $h_2 = -1$ and $h_3 = 0$, and holds for all $n \in \mathbb N$ at all six remaining listed constants $C_{2,0}, C_{3,0}, C_{4,0}, C_{5,0}, C_{6,0}, C_{7,0}$ (`LU2109.conjecture_5_6_pointwise_listed`).
- Part 3 is false for all seven listed $k \in \{1, \dots, 7\}$ at $i = 0$: explicit rational tail bounds $B_k > C_{k,0}$ hold for all $n \ge N_k$ (`LU2109.conjecture_5_6_tail_strict`), and over `EReal` the `Filter.liminf` along `Filter.atTop` is strictly greater than $C_{k,0}$ and hence unequal to $C_{k,0}$ (`LU2109.conjecture_5_6_liminf_listed_false`). Unlisted pairs $(k, i)$ and the exact values of the $\liminf$s are not formalized.

```lean
def LU2109.Ck (k : Nat) : Rat :=
  if k = 1 then 2 / 7
  else if k = 2 ∨ k = 3 then 2 / 3
  else if k = 4 ∨ k = 5 then 64 / 83
  else if k = 6 ∨ k = 7 then 52071130 / 67519091
  else 0

def LU2109.Bk (k : Nat) : Rat :=
  if k = 1 then 153016959022339 / 515781077221579
  else if k = 2 ∨ k = 3 then 153016959022339 / 209747159176901
  else if k = 4 ∨ k = 5 then 5209275830521 / 6755089780305
  else if k = 6 ∨ k = 7 then 4238173174299714643 / 5495513545208280483
  else 0

def LU2109.Nk (k : Nat) : Nat :=
  if k = 1 then 32 else if k = 2 then 16 else if k = 3 then 8
  else if k = 4 then 4 else if k = 5 then 2 else if k = 6 then 3
  else if k = 7 then 2 else 0

theorem LU2109.conjecture_5_6_global_lower :
    ∀ n : Nat, 4 <= n -> (2 : Rat) / 7 * |(h (n - 1) : Rat)| <= |(h n : Rat)|

theorem LU2109.conjecture_5_6_global_lower_eq_iff :
    ∀ n : Nat, 4 <= n -> ((2 : Rat) / 7 * |(h (n - 1) : Rat)| = |(h n : Rat)| ↔ n = 15)

theorem LU2109.conjecture_5_6_pointwise_k1_false :
    ¬ ((Ck 1 : Rat) * |(h (2 ^ 1 * (1 : Nat) + 0) : Rat)| <=
      |(h (2 ^ 1 * (1 : Nat) + 0 + 1) : Rat)|)

theorem LU2109.conjecture_5_6_pointwise_listed :
    ∀ k : Nat, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ->
      ∀ n : Nat, (Ck k : Rat) * |(h (2 ^ k * n + 0) : Rat)| <=
        |(h (2 ^ k * n + 0 + 1) : Rat)|

theorem LU2109.conjecture_5_6_tail_strict :
    ∀ k : Nat, 1 <= k -> k <= 7 ->
      (Ck k : Rat) < (Bk k : Rat) ∧
      ∀ n : Nat, Nk k <= n ->
        (Bk k : Rat) * |(h (2 ^ k * n) : Rat)| <= |(h (2 ^ k * n + 1) : Rat)|

theorem LU2109.conjecture_5_6_liminf_listed_false :
    ∀ k : Nat, 1 <= k -> k <= 7 ->
      (((Ck k : Real) : EReal) <
        Filter.liminf (fun n : Nat =>
          ((|(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)|) : EReal))
          Filter.atTop) ∧
      (Filter.liminf (fun n : Nat =>
          ((|(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)|) : EReal))
          Filter.atTop ≠ ((Ck k : Real) : EReal))
```

**How the proof works.** Reusing the 32-step block matrices $F_{6,\pm 1}$, invariant intervals $J_{\pm 1}$ and `zQ_block_mem` from `LU55_Blocks`, the integer cross-product certificates `cert56Z`, `cert56TwoZ` and `cert56DenZ` (closed by `decide +kernel` in `LU56_Bounds`) bound $|z_{32k+s}|$ and $|t_{32k+s} + 1/z_{32k+s}|$ on every block image interval. One-step block bounds give $|z_{m+1}| \ge B_1$ and $|t_m + 1/z_m| \ge B_2$ for all $m \ge 32$ (hence the global bound $> 2/7$ for $n \ge 64$, as well as the strict tail bounds for $k = 1, \dots, 5$). For $k = 6, 7$ and $64m \ge 192$, if $t_{m-1} \ne t_m$ then $|z_{32m} + t_m| < 1$ so $|z_{32m+1}| > 1 > B_6$; if $t_{m-1} = t_m$ then the cube-free property `t_no_three_eq` forces $t_{m-2} = -t_m$, so $z_{32m+1}$ lies in the two-step image of $J_{t_{m-3}}$ under $R_{t_m} F_{6,t_m} F_{6,-t_m}$, whose four combinations all satisfy $|z_{32m+1}| \ge B_6 > C_{6,0}$. Finite segments below the thresholds are checked in integer form by `decide` / `decide +kernel`, and `Filter.le_liminf_of_le` lifts the rational tail bounds to `EReal`. `LU56_Bounds` and `LU56_Main` use local `maxHeartbeats` / `maxRecDepth` options for the finite segments and two-step algebra; there is no `sorry`, `admit`, `native_decide` or custom `axiom`.

## Permutation automata in prime-power bases: the complete-power window formula

This section extends the permutation-automaton results in `PermSC_*.lean` above to bases of the form $b = q^p$ with $m = k q^s$ and $1 \le s < p$. Let $\sigma$ be a finite type and $\delta$ assign to each digit an element of $\mathrm{Equiv.Perm}\,\sigma$ (digit 0 is the identity, `hδ0 : δ 0 = 1`). Let $c_0 : \sigma$ be the initial state and $F \subseteq \sigma$ the accepting set, with the convention of `PermSC.run` and the published definitions `sc`, `LP` and `XP`. The presenter is assumed minimal, in the form `PPSpec.MinimalPresenter`: every state is reachable from $c_0$ and the behavior map `beh` is injective. For $0 \le \beta < k$ put $g_\beta(d) = \lfloor (\beta b + d)/m \rfloor$ and let $I_\beta = [L_\beta, U_\beta)$ be the full range of $g_\beta$ (`PPSpec.windowL`, `PPSpec.windowU`, `PPSpec.window`; the first coordinate is kept). A label in layer $\beta$ is a pair $(\psi_{\alpha,\beta}(t), a_{\alpha,\beta}(t))$ consisting of the window function and one accept bit, and $n_\beta$ (`PPSpec.nBeta`) counts the labels in that layer.

```lean
theorem PPSpec.sc_LP_empty (b k s r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F (k * b ^ s) r) = 1

theorem PPSpec.sc_LP_window (b q p s k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hp : 2 ≤ p) (hs : 1 ≤ s) (hsp : s < p)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F (k * q ^ s) r) =
      ∑ β ∈ Finset.range k,
        nBeta b q p s k β (by rw [hb]; exact pow_pos (by omega) p) δ F r

theorem PPSpec.sc_LP_window_aligned (b q p k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hp : 0 < p) (hk : 0 < k)
    (hkq : Nat.Coprime k q) (hr : r < k * b)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F (k * b) r) =
      k * Nat.card (Cmin b δ c0 F) + Nat.card (Acc b δ c0 F)
```

Here $\sigma$ is finite (`[Finite σ]`), and the displayed names are in `namespace PPSpec` with `open EJC28P12` and `open PermSC`, as in `Proofs/PP_Main.lean`. The same aligned statement is also proved in `PPAligned.sc_LP_window_aligned` (`Proofs/PP_Aligned.lean`), where `MinimalPresenter` is repeated in that namespace.

**Relation to the aligned and group-valued formulas.** No hypothesis is dropped: the window formula assumes $b = q^p$, $2 \le q$, $2 \le p$, $1 \le s < p$, $0 < k$, $\gcd(k,q) = 1$, $r < k q^s$, `δ 0 = 1`, a minimal presenter in the reachable-and-behavior-injective form, and a nonempty language; the aligned case assumes $b = q^p$, $2 \le q$, $0 < p$, $0 < k$, $\gcd(k,q) = 1$, $r < kb$, `δ 0 = 1`, the same minimality form and nonemptiness. At $s = p$ the window is a single point and the formula is the one-step case $z = 1$ of the aligned law in `PermSC.sc_LP_aligned` above: with `sc_one_eq_card_Cmin` and `accP_eq_card_Acc` it reads $\mathrm{sc}_b(kbX + r) = k\,\mathrm{sc}_b(X) + \mathrm{acc}(X)$, and iterating the multiplier law gives $k\,\mathrm{sc}_b(X) + z\,\mathrm{acc}(X)$. For a commutative presenter the window labels agree with the difference-window classes of the group-valued complete-power formula (a paper result, Corollary "Group-valued window count" in the accompanying preprint; it is not formalized in this repository): equality of window functions is equality of the consecutive-difference window, and the accept bit accounts for the extra term on the layer containing $r$. The permutation statement does not assume commutativity, transitivity or a free action; nonminimal presenters must first be minimized and unreachable states removed. Earlier special cases: for $X = \mathbb{N}$ and $r = 0$ the state complexity of multiples was computed by Alexeev (2004), and Charlier, Cisternino and Massuir (2021) proved $\mathrm{sc}_{2^p}(m\mathcal{T} + r) = 2k + \lceil z/p \rceil$ for the Thue–Morse set in base $2^p$ with $m = k 2^z$, $k$ odd.

**How the proof works.** A prefix $N$ is coded by the pair $(N \bmod m, \mathrm{run}(N/m)\,c_0)$ in `Fin m × σ`. The one-step identity for this coding (`PPSpec.sigma_digit`, `PPSpec.runCoord_sigma`) identifies the left quotient at $N$ with the language of the coordinate automaton `PPSpec.step` at that pair, and reachability makes the coding surjective. Writing the residue uniquely as $c = \alpha k + \beta$, one step has quotient $\alpha q^{p-s} + g_\beta(d)$ and remainder depending only on $(\beta, d)$. Distinct layers $\beta$ are separated by a suffix argument that uses coprimality of $k$ and $q$; inside one layer, two coordinate states have the same left quotient if and only if their window functions and accept bits agree (the forward direction uses the minimality hypothesis, through `PermSC.exists_suffix_sep`, after each digit). Hence the number of left quotients is the sum over layers of the numbers of labels, which is `nBeta`. The window $[L_\beta, U_\beta)$ has no gaps because $g_\beta$ is monotone with successive difference at most 1 (`PPSpec.window_complete`). The empty language gives the single empty quotient. `Proofs/PP_Sanity.lean` records small checks of these conventions (the window at $b = 4$, a noncommuting three-state presenter, the aligned window length, and the unfolding of `nBeta`); none of the main theorems depends on them.

## Permutation automata in a general base: the one-step window formula and its exact range

This section removes the prime-power assumption of the previous one. Fix a base $b \ge 2$ and a multiplier $m \ge 1$, written $m = m_0 b^t$ with $b \nmid m_0$ (so $t$ is the largest exponent with $b^t \mid m$). Put $A_1 = \gcd(m_0, b)$, $K_1 = m_0 / A_1$ and $Q_1 = b / A_1$ (`PPSpec.A1`, `PPSpec.K1`, `PPSpec.Q1`), and let $B_b(m_0) = \prod_{p \mid b} p^{v_p(m_0)}$ be the $b$-part of $m_0$, where $v_p(n)$ is the exponent of the prime $p$ in $n$. The Lean hypothesis `PPSpec.GenHyp m0 b` is `Nat.Coprime (m0 / Nat.gcd m0 b) b`; for $b \ge 2$ and $m_0 \ge 1$ it is equivalent to $B_b(m_0) \mid b$, that is, $v_p(m_0) \le v_p(b)$ for every prime $p \mid b$ (this equivalence is `PPSpec.genHyp_iff_genB_dvd` in the next section). For $0 \le \beta < K_1$ the window $[L_\beta, U_\beta)$ is the full range of $g_\beta(d) = \lfloor (\beta b + d)/m_0 \rfloor$ over $0 \le d < b$ (`PPSpec.genWindow`), a label in layer $\beta$ is a pair $(\psi_{\alpha,\beta}(t), a_{\alpha,\beta}(t))$ with $\alpha < A_1$ (`PPSpec.genPsi`, `PPSpec.genAcceptBit`), $n_\beta$ counts the labels (`PPSpec.genNBeta`), and `PPSpec.genGW` is $\sum_{\beta < K_1} n_\beta$. Presenters, `sc`, `LP`, `XP`, `accP` and `MinimalPresenter` are those of the previous section. Below, $X$ is the language `XP b δ c0 F`, $\mathrm{sc}_b(mX + r)$ is `sc (LP b δ c0 F m r)`, $\mathrm{acc}(X)$ is `accP b δ c0 F`, and $\mathrm{GW}$ is `genGW` at $m_0$ and residue $\lfloor r / b^t \rfloor$.

```lean
theorem PPSpec.sc_gen_empty (b m r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F m r) = 1

theorem PPSpec.sc_gen_window (b m0 r0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hgen : GenHyp m0 b) (hr0 : r0 < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F m0 r0) =
      genGW b m0 (by omega) δ F r0

theorem PPSpec.sc_gen_window_mul (b m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t)
    (hbn0 : ¬ b ∣ m / b ^ t) (hgen : GenHyp (m / b ^ t) b) :
    sc (LP b δ c0 F m r) =
      genGW b (m / b ^ t) (by omega) δ F (r / b ^ t) + t * accP b δ c0 F

theorem PPSpec.sc_gen_necessity (b m0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hnotgen : ¬ Nat.Coprime (m0 / Nat.gcd m0 b) b) :
    sc (LP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} m0 0) <
      genGW b m0 (by omega) (digitSumDelta b) {⟨0, by omega⟩} 0
```

Here $\sigma$ is finite in the first three theorems, and `PPSpec.digitSumDelta b` lets digit $d$ act on `Fin (b - 1)` as the $d$-th power of `finRotate (b - 1)`, so the presenter with initial state 0 and accepting set $\{0\}$ recognizes the numbers whose base-$b$ digit sum is divisible by $b - 1$.

**What the four theorems say together.**

- Sufficiency (`sc_gen_window`, `sc_gen_window_mul`): if $B_b(m_0) \mid b$, then $\mathrm{sc}_b(mX + r) = \mathrm{GW} + t\,\mathrm{acc}(X)$ for every nonempty $X$ given by a minimal permutation presenter with digit 0 acting as the identity, and every $0 \le r < m$. Nonminimal presenters must first be minimized and unreachable states removed; the empty language is covered by `sc_gen_empty`.
- Necessity (`sc_gen_necessity`) is existential: if $B_b(m_0) \nmid b$, the digit-sum presenter at residue 0 has $\mathrm{sc}_b(m_0 X) < \mathrm{GW}$, so the window count overcounts. `sc_gen_necessity` is stated for $m = m_0$ ($t = 0$); `sc_gen_necessity_mul` in `Proofs/PPGen_NecMul.lean` gives the general form $m = m_0 b^t$, with the common term $t\,\mathrm{acc}(X)$ added to both sides through the base-multiplier law (`PermSC.sc_LP_mul_pow`). The theorem does not say that the formula fails for every presenter or every residue. For $b = 2$ its hypotheses cannot hold together ($b \nmid m_0$ forces $m_0$ odd, so $B_2(m_0) = 1$), and the Lean proof disposes of that case by contradiction.
- Hence, for fixed $b \ge 2$ and $m_0 \ge 1$ with $b \nmid m_0$: if $B_b(m_0) \mid b$ the window formula holds for every such presenter of a nonempty language and every residue (the empty language gives $\mathrm{sc} = 1$), and if $B_b(m_0) \nmid b$ it fails for at least one presenter and residue (the digit-sum presenter at residue 0). `sc_gen_exact_range` in `Proofs/PPGen_NecMul.lean` states this equivalence as one Lean theorem, with presenters on finite types `σ : Type` (the counterexample presenter lives on `Fin (b - 1)`).

```lean
theorem PPSpec.sc_gen_necessity_mul (b m : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t)
    (hbn0 : ¬ b ∣ m / b ^ t)
    (hnotgen : ¬ GenHyp (m / b ^ t) b) :
    sc (LP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} m 0) <
      genGW b (m / b ^ t) (by omega) (digitSumDelta b) {⟨0, by omega⟩} 0
        + t * accP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩}
theorem PPSpec.sc_gen_exact_range (b m0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0) :
    genB b m0 ∣ b ↔
      ∀ (σ : Type) [Finite σ] (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ),
        δ 0 = 1 → MinimalPresenter b δ c0 F →
        ∀ r0 < m0,
          ((XP b δ c0 F).Nonempty →
            sc (LP b δ c0 F m0 r0) = genGW b m0 (by omega) δ F r0) ∧
          (XP b δ c0 F = ∅ →
            sc (LP b δ c0 F m0 r0) = 1)
```

`genB b m0` is $B_b(m_0)$ (see the next section), and `GenHyp m0 b` is equivalent to $B_b(m_0) \mid b$ by `genHyp_iff_genB_dvd`. The exact description of the left quotients in the remaining case (a bounded-depth truncation of the layers) is formalized in the next section.

For $b = q^p$ and $m_0 = k q^s$ with $\gcd(k, q) = 1$ and $1 \le s < p$, the hypothesis holds with $K_1 = k$ and $Q_1 = q^{p-s}$, the parameters of the previous section.

**How the proof works.** The coordinate coding of the previous section carries over with $K_1$ layers. A residue $c < m_0$ is written $c = \alpha K_1 + \beta$, and one digit step sends layer $\beta$ to quotient $\alpha Q_1 + g_\beta(d)$ with a remainder that depends only on $(\beta, d)$ (`PPSpec.gen_step_layer`; this needs no hypothesis). Distinct layers have distinct left quotients for nonempty languages (`PPSpec.gen_coordLang_ne_of_layer_ne`); this is where the hypothesis enters, as `Nat.Coprime (K1 m0 b) b`, and inside a layer two coordinates have the same left quotient exactly when their labels agree (`PPSpec.gen_coordLang_eq_iff_label`, using minimality). Counting labels per layer gives `genGW` (`PPSpec.gen_card_range_layerKey_eq_sum`). For necessity, `Proofs/PPGen_Nec.lean` picks a prime $p \mid b$ with $v_p(m_0) > v_p(b)$, builds two coordinates $(0, t_1)$ and $(u K_0, t_2)$ in different layers ($K_0 = m_0 / B_b(m_0)$, $u = B_b(m_0) / \gcd(B_b(m_0), b^2)$) whose left quotients coincide for the digit-sum presenter, avoiding a finite forbidden set of states for words of length at most 1, and concludes that the number of left quotients is strictly smaller than the number of layer labels. `Proofs/PPGen_Sanity.lean` checks the hypothesis and window lengths at small parameters ($b = 6$, $m_0 = 4$ fails it; $b = 36$, $m_0 \in \{12, 18\}$ satisfies it).

## Permutation automata in a general base: exact left quotients for all parameters

The previous section's window count is exact only when $B_b(m_0) \mid b$. This section describes the left quotients for every base $b \ge 2$, every $m_0 \ge 1$ and every residue, with no divisibility hypothesis. Put $B = B_b(m_0)$ (`PPSpec.genB b m0`, the product over the primes $p \mid b$ of $p^{v_p(m_0)}$), $K_0 = m_0 / B$ (`PPSpec.genK0`), $\ell^* = \min\{\ell \ge 0 : B \mid b^\ell\}$ (`PPSpec.lstar`, a `Nat.find`), and $\Delta^* = b^{\ell^*} / B$ (`PPSpec.genDelta`). A coordinate $(c, t)$ with $c < m_0$ is written $c = \alpha^* K_0 + \beta^*$ with $\beta^* < K_0$. Its label key `PPSpec.genStarKey` is $\beta^*$ together with three parts:

- the $\ell^*$-step window function: the states $\mathrm{run}(\alpha^* \Delta^* + g)\,t$ for $g$ in the full range of $g^*(E) = \lfloor (\beta^* b^{\ell^*} + E)/m_0 \rfloor$ over $E < b^{\ell^*}$ (`PPSpec.genStarWindow`, `PPSpec.genStarPsi`);
- the accept bit $[c = r \wedge t \in F]$ (`PPSpec.genStarBit`);
- for each $1 \le \ell < \ell^*$, the set of $e < b^\ell$ with $(c b^\ell + e) \bmod m_0 = r$ and $\mathrm{run}(\lfloor (c b^\ell + e)/m_0 \rfloor)\,t \in F$ (`PPSpec.genStarSig`), that is, the accepted suffixes of length $\ell$.

`PPSpec.genStarGW b m0 _ δ F r0` sums, over $\beta^* < K_0$, the number of distinct labels for $\alpha^* < B$ and all states $t$.

```lean
theorem PPSpec.genHyp_iff_genB_dvd {b m0 : ℕ} (hb : 2 ≤ b) (hm0 : 0 < m0) :
    GenHyp m0 b ↔ genB b m0 ∣ b

theorem PPSpec.sc_genstar_layers_ne [Finite σ]
    (b m0 r : ℕ) (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (z z' : Coord σ m0) (hmod : z.1.val % genK0 b m0 ≠ z'.1.val % genK0 b m0) :
    CoordLang b m0 δ F r hm0 z ≠ CoordLang b m0 δ F r hm0 z'

theorem PPSpec.genstar_coordLang_eq_iff_key [Finite σ]
    (b m0 r : ℕ) (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (hb : 0 < b) (hK : 0 < genK0 b m0) (z z' : Coord σ m0) :
    CoordLang b m0 δ F r hm0 z = CoordLang b m0 δ F r hm0 z' ↔
      genStarKey b m0 r hb hK δ F z = genStarKey b m0 r hb hK δ F z'

theorem PPSpec.sc_genstar_window (b m0 r0 : ℕ)
    (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr0 : r0 < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F m0 r0) = genStarGW b m0 (by omega) δ F r0

theorem PPSpec.sc_genstar_window_mul (b m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t) :
    sc (LP b δ c0 F m r) =
      genStarGW b (m / b ^ t) (by omega) δ F (r / b ^ t) + t * accP b δ c0 F
```

`PPSpec.sc_genstar_empty` restates `sc_gen_empty` (the empty language has state complexity 1 for every $m$). In the last four theorems $\sigma$ is finite. `CoordLang b m0 δ F r hm0 z` is the left quotient at the coordinate $z$; by `PPSpec.qT_eq_coordLang` it is the left quotient of $m_0 X + r$ after any prefix coded by $z$.

**What the theorems say.** Coordinates in different classes modulo $K_0$ never have the same left quotient (`sc_genstar_layers_ne`). Two coordinates have the same left quotient exactly when their label keys agree (`genstar_coordLang_eq_iff_key`), so the number of left quotients is the number of keys (`sc_genstar_window`), and stripping $b^t$ adds $t\,\mathrm{acc}(X)$ (`sc_genstar_window_mul`, which only needs $m = (m / b^t) b^t$, not $b \nmid m / b^t$). When $\ell^* \le 1$ the short-suffix part is empty. When $\ell^* \ge 2$ it is the truncation of the left quotient at word length below $\ell^*$; this is an exact description, not a closed arithmetic formula for its number of values. `genHyp_iff_genB_dvd` states that the hypothesis of the previous section is $B_b(m_0) \mid b$.

**How the proof works.** Since $B \mid b^{\ell^*}$ and $m_0 = K_0 B$, reading a block of $\ell^*$ digits of value $E$ from $c = \alpha^* K_0 + \beta^*$ gives quotient $\alpha^* \Delta^* + g^*(E)$ and a remainder that depends only on $(\beta^*, E)$ (`PPSpec.genstar_block_runCoord`). Words of length at least $\ell^*$ are split after their first $\ell^*$ digits, so equal window functions give equal states after the block, and shorter words are covered by the accept bit and the short-suffix sets. Conversely, equal left quotients after one block give equal behaviours, hence equal states by minimality. Different classes modulo $K_0$ are separated by an accepted suffix of length $\ell \ge \ell^*$: equal acceptance would give $m_0 \mid (c' - c) b^\ell$, and cancelling $B$ and using $\gcd(K_0, b) = 1$ gives $c \equiv c' \pmod{K_0}$. Counting keys per class is the same disjoint-union argument as before.

## IJAC 25(7): Kinyon-Wanless Problem 1

M. Kinyon and I. M. Wanless, *Loops with exponent three in all isotopes*, Internat. J. Algebra Comput. 25(7) (2015), 1159–1177 (arXiv:1103.0054). A loop is a van Rees loop if every loop isotope of it has exponent three. Theorem 2 there shows that van Rees loops form the variety of loops defined by

- (vR1) x(y\\(xz)) = y(x\\(yz)),
- (vR2) ((xy)/z)y = ((xz)/y)z.

Problem 1 asks for a loop satisfying (vR1) and (xx)x = x(xx) = ε but not (vR2).

**Answer: yes.** On Q = (ℤ/3ℤ)³ let g(x) = (x₂ + x₂²)(1 + 2x₁²) and x·y = (x₁ + y₁, x₂ + y₂, x₃ + y₃ + g(x)·y₁), with identity ε = (0, 0, 0). This is a loop of order 27 with exponent three that satisfies (vR1). (vR2) fails at x = (0, 1, 0), y = (0, 0, 0), z = (1, 0, 0), where the two sides are (2, 1, 0) and (2, 1, 2). The loop does not satisfy (xy·y)y = x, so it does not answer Problem 2 of the same paper.

Lean statement (`KWmul`, `KWldiv`, `KWrdiv` and `KW_e` are the multiplication, the two divisions and the identity, defined explicitly in `Proofs/KW_Problem1.lean`):

```lean
theorem kw_problem1 :
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWldiv x (KWmul x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWmul x (KWldiv x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWrdiv (KWmul x y) y = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3, KWmul (KWrdiv x y) y = x) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3, KWmul KW_e x = x ∧ KWmul x KW_e = x) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3,
      KWmul x (KWldiv y (KWmul x z)) = KWmul y (KWldiv x (KWmul y z))) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3,
      KWmul (KWmul x x) x = KW_e ∧ KWmul x (KWmul x x) = KW_e) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3,
      KWmul (KWrdiv (KWmul x y) z) y = KWmul (KWrdiv (KWmul x z) y) z)
```

**How the proof works.** The divisions are explicit: x\\z = (z₁ − x₁, z₂ − x₂, z₃ − x₃ − g(x)(z₁ − x₁)) and z/y = (z₁ − y₁, z₂ − y₂, z₃ − y₃ − g(z₁ − y₁, z₂ − y₂)·y₁). The quasigroup and identity laws are polynomial identities over ℤ/3ℤ, closed coordinatewise by `ring`. For (vR1) the two sides differ coordinatewise by an integer polynomial multiple of 3, closed by `linear_combination` with (3 : ℤ/3ℤ) = 0. Exponent three is a 27-case `decide`, and the (vR2) witness `kw_vR2_witness` is a single `decide`.

## IJAC 25(7): Kinyon-Wanless Problem 2

Same paper. Theorem 3 there rewrites (vR1) and (vR2) for loops as the magma identities

- (vRL1) x(x(xy)) = y,
- (vRL2) ((xy)y)y = x,
- (vRL3) x(y(y(xz))) = y(x(x(yz))),
- (vRL4) (((xy)z)z)y = (((xz)y)y)z,

where juxtaposition is read as left-associated multiplication. Problem 2 asks whether there is a loop satisfying (vRL1), (vRL2) and (vRL3) but not (vRL4).

**Answer: yes.** On Q = (ℤ/3ℤ)⁴ let

x·y = (x₁ + y₁, x₂ + y₂, x₃ + y₃ + x₁y₂, x₄ + y₄ + x₃y₃ + x₃y₁y₂ + x₁x₃y₂),

with identity ε = (0, 0, 0, 0). This is a loop of order 81 with exponent three that satisfies (vRL1), (vRL2) and (vRL3). (vRL4) fails at x = (0, 0, 0, 0), y = (0, 1, 0, 0), z = (1, 0, 0, 0), where (((xy)z)z)y = (2, 2, 2, 0) and (((xz)y)y)z = (2, 2, 2, 1). The quotient by the last coordinate is the order-27 loop with product (x₁ + y₁, x₂ + y₂, x₃ + y₃ + x₁y₂) (the Heisenberg group of order 27), which satisfies all four identities; the failure is in the last coordinate and needs the whole cocycle x₃y₃ + x₃y₁y₂ + x₁x₃y₂ (with only the quadratic term, or only the two cubic terms, each of (vRL1) to (vRL4) fails). Since (vRL1) and (vRL2) give x\y = x(xy) and x/y = (xy)y, this loop also satisfies (vR1) and fails (vR2), so it is a second example for Problem 1, one that in addition satisfies (vRL2).

Lean statement (`KW2mul`, `KW2ldiv`, `KW2rdiv` and `KW2_e` are the multiplication, the two divisions x\z := x(xz) and z/y := (zy)y, and the identity, defined in `Proofs/KW_Problem2.lean`):

```lean
theorem kw_problem2 :
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2ldiv x (KW2mul x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2mul x (KW2ldiv x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2rdiv (KW2mul x y) y = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2mul (KW2rdiv x y) y = x) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW2mul KW2_e x = x ∧ KW2mul x KW2_e = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul x (KW2mul x (KW2mul x y)) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul (KW2mul (KW2mul x y) y) y = x) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul x (KW2mul y (KW2mul y (KW2mul x z))) =
        KW2mul y (KW2mul x (KW2mul x (KW2mul y z)))) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW2mul (KW2mul (KW2mul (KW2mul x y) z) z) y =
        KW2mul (KW2mul (KW2mul (KW2mul x z) y) y) z)

theorem kw2_exp3 (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    KW2mul x (KW2mul x x) = KW2_e ∧ KW2mul (KW2mul x x) x = KW2_e
```

**How the proof works.** Every universal identity is checked coordinatewise: the two sides are integer polynomials in the coordinates whose difference is either 0 (closed by `ring`) or 3 times an explicit integer polynomial (closed by `linear_combination` with (3 : ℤ/3ℤ) = 0). No reduction x³ = x is needed. The (vRL4) witness `kw2_vRL4_witness` is a single `decide`. Both theorems depend only on `propext` and `Quot.sound`. The example was found by solving the cocycle equations for central extensions of order-27 loops by ℤ/3ℤ as linear systems over ℤ/3ℤ and then minimizing the cocycles; an independent recomputation of the full 81 × 81 table confirms (vRL1) to (vRL3) for all triples and the failure of (vRL4) for 157464 of the 531441 triples.

## IJAC 25(7): Kinyon-Wanless Problem 6

Same paper. Theorem 11 there shows that for a van Rees loop (Q, ·) and c ∈ Q the operation x ∘_c y = (x/c)((y/c)\x) makes Q a Steiner quasigroup (commutative, idempotent, x ∘ (x ∘ y) = y). Problem 6 asks whether (Q, ∘_c) is always a van Rees quasigroup, i.e. satisfies (vR1) x(y\(xz)) = y(x\(yz)) and (vR2) ((xy)/z)y = ((xz)/y)z of Theorem 2. For a Steiner quasigroup both divisions equal the operation itself, so (vR1) reads x ∘ (y ∘ (x ∘ z)) = y ∘ (x ∘ (y ∘ z)). The authors note that an affirmative answer, together with the Steiner case of their Conjecture 1, would settle Conjecture 1.

**Answer: no.** On Q = (ℤ/3ℤ)⁴ let

x·y = (x₁ + y₁, x₂ + y₂, x₃ + y₃ + f(x, y), x₄ + y₄ + g(x, y)),

f = x₂y₁ + x₁y₂ + 2x₂y₁²y₂ + 2x₁y₁y₂² + 2x₁x₂²y₁ + 2x₁²x₂y₂,

g = x₃y₂² + 2x₂y₂y₃ + x₂x₃y₂ + 2x₂²y₃ + x₂y₁y₂² + x₂y₁²y₂ + x₂²y₁y₂ + 2x₂²y₁² + 2x₁x₂y₂² + x₁x₂y₁y₂ + 2x₁x₂²y₂ + x₁x₂²y₁,

with identity 0. This is a non-associative loop of order 81 satisfying (vRL1)–(vRL4), hence a van Rees loop. For c = 0, (vR1) for ∘_c fails at x = (0, 0, 0, 0), y = (0, 1, 0, 0), z = (1, 0, 0, 0), with sides (2, 1, 0, 0) and (2, 1, 0, 1), and (vR2) fails at the same triple, with sides (1, 1, 2, 2) and (1, 1, 2, 1). A computer check of the full table (not formalized) shows that (vR1) and (vR2) fail for ∘_c for every one of the 81 keys c, each for 157464 of the 531441 triples.

Lean statement (`KW6mul`, `KW6ldiv`, `KW6rdiv`, `KW6_e` and `KW6st` are the multiplication, the two divisions x\z := x(xz) and z/y := (zy)y, the identity, and c, x, y ↦ x ∘_c y, defined in `Proofs/KW_Problem6.lean`):

```lean
theorem kw_problem6 :
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6ldiv x (KW6mul x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6mul x (KW6ldiv x y) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6rdiv (KW6mul x y) y = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6mul (KW6rdiv x y) y = x) ∧
    (∀ x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, KW6mul KW6_e x = x ∧ KW6mul x KW6_e = x) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul x (KW6mul x (KW6mul x y)) = y) ∧
    (∀ x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul (KW6mul (KW6mul x y) y) y = x) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul x (KW6mul y (KW6mul y (KW6mul x z))) =
        KW6mul y (KW6mul x (KW6mul x (KW6mul y z)))) ∧
    (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6mul (KW6mul (KW6mul (KW6mul x y) z) z) y =
        KW6mul (KW6mul (KW6mul (KW6mul x z) y) y) z) ∧
    (∀ c x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6st c x (KW6st c x y) = y ∧ KW6st c (KW6st c y x) x = y ∧
        KW6st c x y = KW6st c y x ∧ KW6st c x x = x) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6st (0, 0, 0, 0) x
          (KW6st (0, 0, 0, 0) y (KW6st (0, 0, 0, 0) x z)) =
        KW6st (0, 0, 0, 0) y
          (KW6st (0, 0, 0, 0) x (KW6st (0, 0, 0, 0) y z))) ∧
    ¬ (∀ x y z : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      KW6st (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (KW6st (0, 0, 0, 0) x y) z) y =
        KW6st (0, 0, 0, 0)
          (KW6st (0, 0, 0, 0) (KW6st (0, 0, 0, 0) x z) y) z)
```

**How the proof works.** The four division laws show that x(xz) and (zy)y are the two divisions of the loop. Every universal identity is checked coordinatewise: in the first three coordinates the difference of the two sides is 0 or 3 times an integer polynomial; in the fourth coordinate it is an explicit combination Σ Aᵢ(vᵢ³ − vᵢ) + 3B, closed by `linear_combination` with t³ = t in ℤ/3ℤ (`kw6_cube`) and (3 : ℤ/3ℤ) = 0 (`kw6_three`). The two failures for ∘_0 are single `decide` witnesses (`kw6_st_vR1_witness`, `kw6_st_vR2_witness`). The loop was found as a two-step central extension (ℤ/3ℤ² by ℤ/3ℤ, then by ℤ/3ℤ again) by solving the identities as linear systems over ℤ/3ℤ and then minimizing a polynomial presentation of the cocycles.

## Kinyon–Phillips–Vojtěchovský Problem 5.8 的一个 32 阶例子

M. Kinyon、J. D. Phillips、P. Vojtěchovský 的 *C-loops: extensions and constructions*，J. Algebra Appl. 6 (2007), 1–20，arXiv:math/0412390，Problem 5.8 询问哪些交换群 K 与 Steiner loop Q 可以实现为非 flexible C-loop C 的核与商 C/K。这里形式化其中 K ≅ (ℤ/2ℤ)²、Q ≅ (ℤ/2ℤ)³ 的一个例子。一般 iff 判据（限初等交换 2-群情形）另见下文 CLoop58.Criterion 小节；最小性未在这里形式化。

载体为 `Fin 8 × (ZMod 2 × ZMod 2)`，乘法由 `CLoop58.cmul` 给出，即

`(x,a)(y,b) = (x xor y, a + P^{h(x)}b + f(x,y))`。

其中 h 是 x 的奇偶性，P 交换 K 的两个坐标，f 的完整定义见 [`Proofs/CLoop58Defs.lean`](Proofs/CLoop58Defs.lean)。[`CLoop58.cloop_problem58_example`](Proofs/CLoop_Problem58.lean) 的逐字 Lean 陈述同时给出以下结论。

- `(0,(0,0))` 为双侧单位元，左右平移均为单射。在此有限载体上，这给出 loop 性质。
- C 恒等式 `x(y(yz)) = ((xy)y)z` 对全部三元组成立。
- flexible 恒等式在 `x=(1,(0,0))`、`y=(2,(0,0))` 失败，具体见证另见 `CLoop58.c_nonflexible`。
- 左核、中核、右核均精确等于 `K = {0} × (ZMod 2 × ZMod 2)`。主定理分别证明 K 中每个元素属于三核，以及 K 外每个元素均不属于三核。
- `CLoop58.normalK` 的三条平移条件成立，第一坐标投影为同态，其核恰为 K。投影的商运算是 `Fin 8` 上的 XOR，即 Q ≅ (ℤ/2ℤ)³，且满足三条 Steiner 恒等式。
- 奇偶性映射 h 为非零同态 Q → ℤ/2ℤ。

证明分为四个模块。`CLoop58Defs` 定义运算与基本性质，`CLoop58Loop` 证明 loop 性质、C 恒等式及非 flexible 见证，`CLoop58Nuc` 证明核、正规性和投影性质，`CLoop_Problem58` 组装主定理。有限检查使用内核核验的 `decide`，较大的检查按第一坐标拆分。没有使用 `native_decide`。公理检查文件为 [`Proofs/Check/CLoop_Problem58.lean`](Proofs/Check/CLoop_Problem58.lean)。

### 一般 iff 判据（初等交换 2-群情形）

除上述 32 阶例子外，本仓库还形式化了 Problem 5.8 在初等交换 2-群情形下的一般判据，主定理为 `CLoop58.Criterion.criterion`，其目标命题为 `CLoop58.Criterion.Target`，定义与陈述见 [`Proofs/CLoop58CriterionCore.lean`](Proofs/CLoop58CriterionCore.lean) 与 [`Proofs/CLoop58Criterion.lean`](Proofs/CLoop58Criterion.lean)：

```lean
def Target (K : Type u) [AddCommGroup K] (e : Q) (q : Q → Q → Q) : Prop :=
  (∀ a : K, a + a = 0) → MoreThanTwo (0 : K) → Steiner e q → MoreThanTwo e →
    (Realized K e q ↔ HasCharacter e q)

theorem criterion {Q : Type v} (K : Type u) [AddCommGroup K] (e : Q) (q : Q → Q → Q) :
    Target K e q
```

即：对任意（有限或无限）初等交换 2-群 K（即加法交换群且每个元满足 a+a=0，并满足 |K|>2，形式上为 `MoreThanTwo (0 : K)`）与 Steiner 环 Q（`Steiner e q`，并满足 |Q|>2，形式上为 `MoreThanTwo e`），有 `Realized K e q ↔ HasCharacter e q`。这里 `Realized K e q` 字面要求存在非 flexible C-loop C、单射 i : K → C 与满射 π : C → Q 使得左核、中核、右核分别精确等于 ker π（三个核各自判别式同为 π x = e），`HasCharacter e q` 要求存在非零 Bool 特征 h（h e = false，某点取值为 true，且 h(q x y) 为 h x 与 h y 的异或）。

范围注：`Realized` 的三核分别等于 ker π 是字面定义。C-loop 的三核彼此相等（从而可取单一核 K）属于文献结果（Phillips–Vojtěchovský, *C-loops: an introduction*, arXiv:math/0701711, Cor. 2.5，Kinyon–Phillips–Vojtěchovský, J. Algebra Appl. 6 (2007), Prop. 2.2 证明引用），本仓库未形式化该三核相等命题，判据不依赖它。判据仅覆盖初等交换 2-群 K（每个元自逆）与 Steiner 环 Q；不覆盖一般交换群 K，一般分类与最小性问题也不在本次形式化范围内。`HasCharacter` 中的 h 以 Bool 编码 ZMod 2 特征。

模块构成（六个库模块加一个检查文件）：`CLoop58CriterionCore` 定义 Steiner、Realized、HasCharacter、Target 与像群、扩张 C 恒等式、混合块核排除等基础引理；`CLoop58CriterionAction` 由 Realized 数据构造核与商作用；`CLoop58CriterionLinear` 给出两项线性代数构造（交换子群的分离泛函与交换 A/B 的对合自同构，允许无限维）；`CLoop58CriterionBlocks` 定义全局 factor set 并证明单位行列、对角值、I1、I2 与混合块边条件；`CLoop58CriterionExtension` 在 Q × K 上组装扩张并得 `HasCharacter → Realized`；`CLoop58Criterion` 合成完整 iff 判据。检查文件 [`Proofs/Check/CLoop58Criterion.lean`](Proofs/Check/CLoop58Criterion.lean) 打印判据与五条定理的公理依赖，并以 K = Q = F₂²、q x y = x + y 的显式实例验证接口前提可满足。

构建命令（按依赖顺序逐模块）：

```sh
lake build Proofs.CLoop58CriterionCore
lake build Proofs.CLoop58CriterionAction
lake build Proofs.CLoop58CriterionLinear
lake build Proofs.CLoop58CriterionBlocks
lake build Proofs.CLoop58CriterionExtension
lake build Proofs.CLoop58Criterion
lake build Proofs.Check.CLoop58Criterion
```

## Mella-Pasotti Crazy Knight: the eight residual values in (6.1)

In *A conjecture on the Crazy Knight's Tour Problem* (Mella-Pasotti, arXiv:2311.09054v2), display (6.1) lists k ≤ 245 with a solution for every odd n ≥ k, and omits eight values: 205, 211, 217, 221, 225, 229, 237, 241. Here those eight values are settled in E-type form. The definitions are in [`Proofs/Crazy205_Spec.lean`](Proofs/Crazy205_Spec.lean) and [`Proofs/Crazy_Residual_Spec.lean`](Proofs/Crazy_Residual_Spec.lean); the final statement is `CrazyResidual.crazyResidualTarget` in [`Proofs/Crazy_Residual.lean`](Proofs/Crazy_Residual.lean): for each of the eight k and every n with n % 2 = 1 and k ≤ n, some list E gives `SolvesE n k E`.

This is sufficiency only, in E-type form (C ≡ 1, R determined by E). Necessity is not part of the statement, other k are not claimed, and the full conjecture is not formalized here.

**How the proof works.** Write each odd n ≥ k as n = (k-1) + r + λ(k-1) with r odd in [1, k-2]. If gcd(n, k-1) = 1, the list E = [1] works: this direction is proved in Lean (`single_one_of_coprime` for k = 205, `single_one_of_coprime_gen` in general). The converse direction for E = [1] is not proved in Lean and is not claimed here. For the remaining residue classes, 277 base points (38 for k = 205, then 57, 36, 30, 16, 42, 2, 56 for k = 211, 217, 221, 225, 229, 237, 241) give an initial segment E = List.range' 1 m with `Single` at the smallest n0 = (k-1) + r in the class; `decide` certificates for these finite walks are checked by the kernel (no `native_decide`). Same-E propagation along λ, the return law and the Meets property then extend each base point to all n in its class. The general assembly theorem is `CrazyGen.crazyKTarget_of_bases` in [`Proofs/Crazy_Gen.lean`](Proofs/Crazy_Gen.lean); the k = 205 assembly is in [`Proofs/Crazy205_Final.lean`](Proofs/Crazy205_Final.lean). The theorem `Crazy205Spec.crazy205Target` is the k = 205 case.

Axiom checks: [`Proofs/Check/Crazy205.lean`](Proofs/Check/Crazy205.lean) and [`Proofs/Check/Crazy_Residual.lean`](Proofs/Check/Crazy_Residual.lean). Every theorem checked there depends only on `propext`, `Classical.choice` and `Quot.sound` (the `decide` base certificates depend on no axioms).


## arXiv:2510.19961: Kinyon-Phillips Problems 5.6, 5.8 and 5.11

M. Kinyon and J. D. Phillips, *Loops with squares in two nuclei*, arXiv:2510.19961v2 (2025), end their Section 5 with three existence questions. For a loop with identity e write x^r = x\e for the right inverse. The properties involved are

- LNS (left nuclear squares): (xx)(yz) = ((xx)y)z,
- MNS (middle nuclear squares): (x(yy))z = x((yy)z),
- CS (commuting squares): (xx)y = y(xx),
- ES (endomorphic squaring): (xy)(xy) = (xx)(yy),
- AIP (automorphic inverse property): (xy)^r = x^r y^r.

**Answer: yes to all three.** Each example is a central extension E = A × ℤ/pℤ with (a, s)·(b, t) = (a + b, s + t + f(a, b)) for an abelian group A and an explicit function f with f(0, b) = f(a, 0) = 0.

- Problem 5.6 (LNS, CS and AIP, not ES): A = ℤ/4ℤ × ℤ/2ℤ, p = 3, order 24. f(a, b) = 2 if a ∈ {(0, 1), (2, 1)} and b = (1, 0); f(a, b) = 1 if a ∈ {(0, 1), (2, 1)} and b = (3, 0); f = 0 otherwise. ES fails at x = (0, 1, 0), y = (1, 0, 0): (xx)(yy) = (2, 0, 0) but (xy)(xy) = (2, 0, 1).
- Problem 5.8 (LNS and ES, not AIP): A = ℤ/6ℤ, p = 2, order 12. f(a, b) = 1 if a is odd and b = 4, f = 0 otherwise. AIP fails at x = (1, 0), y = (2, 0): (xy)^r = (3, 0) but x^r y^r = (3, 1).
- Problem 5.11 (LNS, CS, ES and AIP, not MNS): A = ℤ/4ℤ × ℤ/2ℤ, p = 2, order 16. f(a, b) = 1 if a ∈ {(1, 1), (3, 1)} and b = (0, 1), f = 0 otherwise. MNS fails at x = (1, 1, 0), y = (1, 0, 0), z = (0, 1, 0): (x(yy))z = (3, 0, 1) but x((yy)z) = (3, 0, 0).

Elements are written (a₁, a₂, s) for A = ℤ/4ℤ × ℤ/2ℤ and (a, s) for A = ℤ/6ℤ.

Lean statements (`kp56mul`, `kp56ldiv`, `kp56rdiv`, `kp56_one`, `kp56rinv` and the analogous names for 5.8 and 5.11 are the multiplication, the two divisions, the identity and x^r := x\e, defined in `Proofs/KP_TwoNuclei.lean`):

```lean
abbrev KP56 := ZMod 4 × ZMod 2 × ZMod 3
theorem kp_problem56 :
    (∀ x y : KP56, kp56ldiv x (kp56mul x y) = y) ∧
    (∀ x y : KP56, kp56mul x (kp56ldiv x y) = y) ∧
    (∀ x y : KP56, kp56rdiv (kp56mul x y) y = x) ∧
    (∀ x y : KP56, kp56mul (kp56rdiv x y) y = x) ∧
    (∀ x : KP56, kp56mul kp56_one x = x ∧ kp56mul x kp56_one = x) ∧
    (∀ x y z : KP56,
      kp56mul (kp56mul x x) (kp56mul y z) = kp56mul (kp56mul (kp56mul x x) y) z) ∧
    (∀ x y : KP56, kp56mul (kp56mul x x) y = kp56mul y (kp56mul x x)) ∧
    (∀ x y : KP56,
      kp56rinv (kp56mul x y) = kp56mul (kp56rinv x) (kp56rinv y)) ∧
    ¬ (∀ x y : KP56,
      kp56mul (kp56mul x y) (kp56mul x y) =
        kp56mul (kp56mul x x) (kp56mul y y))

abbrev KP58 := ZMod 6 × ZMod 2
theorem kp_problem58 :
    (∀ x y : KP58, kp58ldiv x (kp58mul x y) = y) ∧
    (∀ x y : KP58, kp58mul x (kp58ldiv x y) = y) ∧
    (∀ x y : KP58, kp58rdiv (kp58mul x y) y = x) ∧
    (∀ x y : KP58, kp58mul (kp58rdiv x y) y = x) ∧
    (∀ x : KP58, kp58mul kp58_one x = x ∧ kp58mul x kp58_one = x) ∧
    (∀ x y z : KP58,
      kp58mul (kp58mul x x) (kp58mul y z) = kp58mul (kp58mul (kp58mul x x) y) z) ∧
    (∀ x y : KP58,
      kp58mul (kp58mul x y) (kp58mul x y) =
        kp58mul (kp58mul x x) (kp58mul y y)) ∧
    ¬ (∀ x y : KP58,
      kp58rinv (kp58mul x y) = kp58mul (kp58rinv x) (kp58rinv y))

abbrev KP511 := ZMod 4 × ZMod 2 × ZMod 2
theorem kp_problem511 :
    (∀ x y : KP511, kp511ldiv x (kp511mul x y) = y) ∧
    (∀ x y : KP511, kp511mul x (kp511ldiv x y) = y) ∧
    (∀ x y : KP511, kp511rdiv (kp511mul x y) y = x) ∧
    (∀ x y : KP511, kp511mul (kp511rdiv x y) y = x) ∧
    (∀ x : KP511, kp511mul kp511_one x = x ∧ kp511mul x kp511_one = x) ∧
    (∀ x y z : KP511,
      kp511mul (kp511mul x x) (kp511mul y z) =
        kp511mul (kp511mul (kp511mul x x) y) z) ∧
    (∀ x y : KP511, kp511mul (kp511mul x x) y = kp511mul y (kp511mul x x)) ∧
    (∀ x y : KP511,
      kp511mul (kp511mul x y) (kp511mul x y) =
        kp511mul (kp511mul x x) (kp511mul y y)) ∧
    (∀ x y : KP511,
      kp511rinv (kp511mul x y) = kp511mul (kp511rinv x) (kp511rinv y)) ∧
    ¬ (∀ x y z : KP511,
      kp511mul (kp511mul x (kp511mul y y)) z =
        kp511mul x (kp511mul (kp511mul y y) z))
```

**How the proof works.** The divisions are explicit: for x = (a, s), y = (b, t) and z = (c, u), x\z = (c − a, u − s − f(a, c − a)) and z/y = (c − b, u − t − f(c − b, b)). Every universal statement is a finite check over at most 24³ = 13824 triples, closed by plain `decide` and checked by the kernel; each of the three main theorems sets `maxHeartbeats 1600000` for this. The three failures are single `decide` witnesses (`kp56_es_witness`, `kp58_aip_witness`, `kp511_mns_witness`). The examples were found by solving the cocycle equations of central extensions as linear systems over ℤ/pℤ and then taking a cocycle with the fewest nonzero values (4, 3 and 2 values, minimal within the given A and p by exhaustive enumeration); an independent recomputation of the three Cayley tables confirms all five properties as stated. The paper is formalized in [google-deepmind/formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025), whose README lists these three problems as open.

## Fibonacci Quarterly 33(5): Singmaster's sum=product conjectures

For n ≥ 2 let N(n) be the number of nondecreasing sequences a₁ ≤ … ≤ aₙ of positive integers with a₁ + … + aₙ = a₁ ⋯ aₙ. L. C. Hsu, P. J.-S. Shiue and Y. Wang, *Notes on a conjecture of Singmaster*, Fibonacci Quart. 33(5) (1995), 392–397, report that David Singmaster conjectured in 1992 that N(n) > 1 for n > 444, N(n) > 2 for n > 6324 and N(n) > 3 for n > 11874.

**Answer: the second and third conjectures are false.** N(27744) = 2: the only solutions of length 27744 are 1²⁷⁷⁴²·(2, 27744) (sum = product = 55488) and 1²⁷⁷³⁶·(2, 2, 2, 2, 2, 2, 5, 87) (sum = product = 27840). Since 27744 > 11874 > 6324, both statements fail. The first conjecture (N(n) > 1 for n > 444) is not settled here.

Lean definitions and statements (`Proofs/Singmaster_Sol.lean`, `Proofs/Singmaster_27744.lean`):

```lean
def Sol (n : ℕ) : Set (List ℕ) :=
  {l | l.length = n ∧ l.Pairwise (· ≤ ·) ∧ (∀ a ∈ l, 1 ≤ a) ∧
    l.sum = l.prod}

/-- The two solutions for n = 27744, as explicit lists. -/
def solA : List ℕ := List.replicate 27742 1 ++ [2, 27744]

def solB : List ℕ :=
  List.replicate 27736 1 ++ [2, 2, 2, 2, 2, 2, 5, 87]

theorem sol_eq_pair : Sol 27744 = {solA, solB}

theorem ncard_sol_27744 : (Sol 27744).ncard = 2
```

**How the proof works.** Deleting the 1's from a solution leaves a core c of entries ≥ 2 with length k, product P and sum S, and the solution has length n = P − S + k. `Proofs/Singmaster_Core.lean` defines a search `coresOf n` that extends nondecreasing prefixes one entry at a time with pruning bounds and solves for the last two entries directly, and proves it complete (`coresOf_complete`) and sound (`finishQ_sound`) for every n. The value `coresOf 27744 = [[2, 27744], [2, 2, 2, 2, 2, 2, 5, 87]]` is checked by the kernel: `Proofs/Singmaster_CertL.lean` lists the prefixes of every search layer explicitly (layer sizes 1, 166, 986, 1700, 1511, 937, 478, 222, 97, 42, 18, 7, 3, 1, 0), `Proofs/Singmaster_Cert1.lean` to `Cert4.lean` check each layer step in chunks of 128 prefixes with `decide +kernel`, and `Proofs/Singmaster_EnumGen.lean` assembles the steps. No `native_decide` is used.

## Trans. Comb. 9(4): zero-sum flow numbers of categorical and strong products

M. A. Rashid, S. Ahmad, M. F. Hanif, M. K. Siddiqui and M. Naeem, *Zero-sum flow number of categorical and strong product of graphs*, Trans. Comb. 9(4) (2020), 181-199. A zero-sum flow assigns a nonzero integer to every edge so that the values at every vertex sum to zero, and a zero-sum k-flow has all values of absolute value less than k (Definition 1.1 there). The zero-sum flow number F(G) is the least such k, and F(G) = top if no such k exists (Definition 1.2 there). The categorical product G x H joins two pairs when both coordinates are adjacent (Definition 1.3 there), and the strong product joins distinct pairs when every coordinate is equal or adjacent (Definition 1.4 there).

The paper closes with two open problems. Open Problem 1 reads, verbatim: "Fine the exact value of the zero-sum flow number for the categorical product of path Pn and cycle Cn with complete graph Kn." [sic: "Fine" is in the original; the sense is "Find".] Open Problem 2 reads, verbatim: "Fine the exact value of the zero-sum flow number for the strong product of path Pn and cycle Cn with complete graph Kn." [sic, same remark.]

**Answer.** Here n, m, p are independent. For n >= 2, m >= 3 and p >= 2, the categorical product P_n x C_m x K_p has flow number 2, and the strong product P_n strong-prod C_m strong-prod K_p has flow number 3. The case n = m = p >= 3 is the case asked for in Open Problems 1 and 2.

Lean definitions and statements (namespace `ZSFlow`; `Proofs/ZSF_Defs.lean` and `Proofs/ZSF_Main.lean`):

```lean
def pathG (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u.val + 1 = v.val

def cycleG (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun u v => u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m)

def completeG (p : ℕ) : SimpleGraph (Fin p) :=
  SimpleGraph.fromRel fun _ _ => True

def AdjOrEq {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

def catProd (n m p : ℕ) : SimpleGraph (Fin n × Fin m × Fin p) :=
  SimpleGraph.fromRel fun v w => (pathG n).Adj v.1 w.1 ∧ (cycleG m).Adj v.2.1 w.2.1 ∧
    (completeG p).Adj v.2.2 w.2.2

def strongProd (n m p : ℕ) : SimpleGraph (Fin n × Fin m × Fin p) :=
  SimpleGraph.fromRel fun v w => AdjOrEq (pathG n) v.1 w.1 ∧
    AdjOrEq (cycleG m) v.2.1 w.2.1 ∧ AdjOrEq (completeG p) v.2.2 w.2.2

def IsZeroSumFlow {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (f : Sym2 V → ℤ) : Prop :=
  (∀ v w : V, G.Adj v w → f s(v, w) ≠ 0 ∧ |f s(v, w)| < (k : ℤ)) ∧
    ∀ v, ∑ u ∈ Finset.univ.filter (G.Adj v), f s(v, u) = 0

noncomputable def flowNumber {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ k : ℕ, x = k ∧ ∃ f : Sym2 V → ℤ, IsZeroSumFlow G k f}
```

```lean
theorem flowNumber_catProd (n m p : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    flowNumber (catProd n m p) = ((2 : ℕ) : WithTop ℕ) :=
  flowNumber_eq_two_of hn hm hp ⟨catFlow, cat_isFlow hn hm hp⟩

theorem flowNumber_strongProd (n m p : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    flowNumber (strongProd n m p) = ((3 : ℕ) : WithTop ℕ) := by
  apply flowNumber_eq_three_of hn hm hp
  by_cases hp4 : 4 ≤ p
  · exact ⟨strongBigFlow, strongBig_isFlow hn hm hp4⟩
  · interval_cases p
    · exact ⟨smallFlow2, small2_isFlow hn hm⟩
    · exact ⟨smallFlow3, small3_isFlow hn hm⟩

theorem openProblem1 (n : ℕ) (hn : 3 ≤ n) :
    flowNumber (catProd n n n) = ((2 : ℕ) : WithTop ℕ) :=
  flowNumber_catProd n n n (by omega) (by omega) (by omega)

theorem openProblem2 (n : ℕ) (hn : 3 ≤ n) :
    flowNumber (strongProd n n n) = ((3 : ℕ) : WithTop ℕ) :=
  flowNumber_strongProd n n n (by omega) (by omega) (by omega)

theorem mainTheorems :
    (∀ n m p : ℕ, 2 ≤ n → 3 ≤ m → 2 ≤ p →
      flowNumber (catProd n m p) = ((2 : ℕ) : WithTop ℕ)) ∧
    (∀ n m p : ℕ, 2 ≤ n → 3 ≤ m → 2 ≤ p →
      flowNumber (strongProd n m p) = ((3 : ℕ) : WithTop ℕ)) ∧
    (∀ n : ℕ, 3 ≤ n → flowNumber (catProd n n n) = ((2 : ℕ) : WithTop ℕ)) ∧
    (∀ n : ℕ, 3 ≤ n → flowNumber (strongProd n n n) = ((3 : ℕ) : WithTop ℕ)) :=
```

The seven modules, in dependency order:

- `Proofs/ZSF_Defs.lean`: the factor graphs `pathG`, `cycleG`, `completeG`, the equal-or-adjacent predicate `AdjOrEq`, the products `catProd` and `strongProd`, `IsZeroSumFlow`, `flowNumber`, their decidability instances, and one `fromRel_adj` unfolding lemma per definition.
- `Proofs/ZSF_Nbhd.lean`: coordinatewise neighbour finsets for every vertex, so vertex sums factor; `cat_degree`, `strong_degree` and `strong_degree_endpoint` (degree `6p - 1` at a path endpoint), and `no_two_flow_of_odd_degree`.
- `Proofs/ZSF_Lower.lean`: no zero-sum k-flow with k <= 1 on a graph with an edge (`no_flow_le_one`), and the lower bounds 2 and 3 for the two products.
- `Proofs/ZSF_Cat.lean`: the categorical construction `catFlow`, the product of three sign factors sP, sC and sK, with `cat_isFlow`.
- `Proofs/ZSF_StrongBig.lean`: the strong product at p >= 4, the two labellings `thetaVal` and `uVal` at cyclic distance, combined into `strongBigFlow`, with `strongBig_isFlow`.
- `Proofs/ZSF_StrongSmall.lean`: the strong product at p = 2 and p = 3, explicit 36-class tables (`tableP2`, `tableP3`) evaluated by `smallG2` and `smallG3`, giving `smallFlow2` and `smallFlow3`, with `small2_isFlow` and `small3_isFlow`.
- `Proofs/ZSF_Main.lean`: exactness from a construction plus the lower bounds (`flowNumber_eq_two_of`, `flowNumber_eq_three_of`), the four main theorems, and `mainTheorems`, checked by `Proofs/Check/ZSFlow.lean`.

**How the proof works.** The lower bounds come first: k <= 1 admits no flow on a graph with an edge, and the strong product has an endpoint vertex of degree 6p - 1, which is odd, so values +-1 at an odd number of edges cannot sum to zero there; hence no zero-sum 2-flow. For the categorical product the edge label is the product sP * sC * sK of three signs read at the canonical endpoint (`catG`, lifted to `catFlow`): in each path slice the two cycle contributions cancel, and each vertex sum factors as a product of slice sums. For the strong product at p >= 4 the label combines two labellings on the K_p coordinate: a cyclic-distance table `thetaVal` whose rows sum to zero after a diagonal filler `-thetaC p`, and a second table `uVal` with vanishing incident sums, used on the pure-K block. At p = 2 and p = 3 the labels are 36-class tables, and vertex sums are checked by splitting into the same-i block (pure-K plus the two cycle blocks, a constant +2 or +4 at p = 3 and +5 or +10 at p = 2) and the cross-i blocks (-2 at p = 3, -5 at p = 2). `ZSF_Main` then combines each construction with the lower bounds. No `native_decide` is used.

## Advances in Combinatorics 2022:4: Beluhov's Conjecture 1 on the least non-multiple size

Nikolai Beluhov, *Leaper Tours*, Advances in Combinatorics 2022:4 (arXiv:2104.13017). Section 10 of the paper renames the parameters `(a, b)` with `0 < a < b` and `gcd(a, b) = 1`. Let `muDiv` be the smallest positive integer `n` such that `a + b` does not divide `n` and the projection graph `(a, b, n)` is Hamiltonian, as defined in Section 10. Put `d = b - a` and `alpha = floor(b / d)`. Beluhov states Conjecture 1 in Section 10 as follows. Suppose `2a > b`, let `d = b - a` and `alpha = floor(b / d)`. Then `alpha(a + b) < muDiv <= alpha(a + b) + d` when `d >= 2`, and `muDiv = (alpha - 1)(a + b) + 1` when `d = 1`. [The paper prints muDiv and alpha as symbols and the inequalities as mathematical symbols.] The paper reports verification for the coprime pairs `0 < a < b < 2a` with `d <= 7` and `alpha <= 7`.

**What is proved.** For `d = 1` and `a >= 2`, `muDiv a (a + 1) = a(2a + 1) + 1`. For `d >= 2`, with `a < b < 2a` and `gcd(a, b) = 1`, `alpha(a + b) < muDiv a b <= alpha(a + b) + d`, where `alpha = floor(b / (b - a))` and `d = b - a`. The value `muDiv 1 2 = 4` is Lemma 4 of Beluhov (Section 3); it is not formalized here. No claim is made here about `Pi(1, 2, n)` for other `n`.

Lean definitions and statements (namespace `Leaper`; `Proofs/MuDiv_Defs.lean`, `Proofs/MuDiv_Lower.lean`, `Proofs/MuDiv_LowerGen.lean`, `Proofs/MuDiv_Gen.lean`):

```lean
noncomputable def muDiv (a b : ℕ) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ n : ℕ, x = n ∧ 0 < n ∧ ¬ (a + b) ∣ n ∧
    ∃ E : Finset (Sym2 (Fin n)), IsTour (piGraph a b n) E}
```

```lean
theorem muDiv_eq_top (a : ℕ) (ha : 2 ≤ a) :
    muDiv a (a + 1) = ((a * (2 * a + 1) + 1 : ℕ) : WithTop ℕ)

theorem lt_muDiv_gen (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) :
    ((b / (b - a) * (a + b) + 1 : ℕ) : WithTop ℕ) ≤ muDiv a b

theorem muDiv_le_gen (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) :
    muDiv a b ≤ ((b / (b - a) * (a + b) + (b - a) : ℕ) : WithTop ℕ)
```

The lower bound `lt_muDiv_gen` gives `alpha(a + b) + 1 <= muDiv a b`, hence `alpha(a + b) < muDiv a b`. The upper bound `muDiv_le_gen` gives `muDiv a b <= alpha(a + b) + d`. Together they are the `d >= 2` case. The `d = 1` theorems are `le_muDiv_top` and `muDiv_le_top` in `Proofs/MuDiv_Lower.lean` and `Proofs/MuDiv_Upper.lean`, assembled as `muDiv_eq_top`. The check files are `Proofs/Check/MuDivUpper.lean`, `Proofs/Check/MuDivEq.lean`, `Proofs/Check/MuDivGen.lean`, `Proofs/Check/MuDivGen2.lean` and `Proofs/Check/MuDivGen3.lean`.

The fifteen modules, in dependency order:

- `Proofs/MuDiv_Defs.lean`: the definition `muDiv` and the interface lemmas connecting a tour at a non-multiple size to an upper bound and absence of tours below a threshold to a lower bound, with the 2-factor bridge.
- `Proofs/MuDiv_UpperSeg.lean`: value segments for the `d = 1` tour at `n = a(2a + 1) + 1`, with membership, disjointness and length facts.
- `Proofs/MuDiv_Upper.lean`: the Hamiltonian cycle at `n = a(2a + 1) + 1` for `a >= 2` (`exists_tour_top`, `muDiv_le_top`).
- `Proofs/MuDiv_LowerCount.lean`: block sums for the sign `thSign` and the pure-B gap count used by the lower-bound certificates.
- `Proofs/MuDiv_LowerCert.lean`: the splice sign certificate `sgnA` / `sgnB` / `sgnBr` and its gap count.
- `Proofs/MuDiv_Lower.lean`: the certificate lemma for `d = 1` and `muDiv_eq_top`: `muDiv a (a + 1) = a(2a + 1) + 1` for `a >= 2` (`le_muDiv_top`, `no_twoFactor_below`).
- `Proofs/MuDiv_LowerGen.lean`: the splice certificate family for `d >= 2` and `lt_muDiv_gen` (`no_twoFactor_below_gen`).
- `Proofs/MuDiv_UpperA2.lean`: the Hamiltonian cycle at `n = 2(a + b) + d` for `alpha = 2` (`exists_tour_alpha2`, `muDiv_le_alpha2`), with the generic `valRel2` and position machinery.
- `Proofs/MuDiv_UpperA3.lean`: the Hamiltonian cycle at `n = 3(a + b) + d` for `alpha = 3` (`exists_tour_alpha3`, `muDiv_le_alpha3`).
- `Proofs/MuDiv_GenSeg.lean`: the general sector base: `GenParams`, the sector coordinates and their bijection, segment definitions with chain, head, last, length, membership and nodup facts, the `JFp` / `JGs` bijections, and the sector covering fact.
- `Proofs/MuDiv_GenEven.lean`: the general upper bound for even `alpha` (`exists_tour_gen_even`), with its own de-duplicated block variants.
- `Proofs/MuDiv_GenOddA.lean`: the odd `alpha` seam pieces with de-duplicated blocks (`downPairO`, `upGroupO`, `spiralSectorO`, `bottomOddO`, `excursionO`) and their chain, head, last and length facts.
- `Proofs/MuDiv_GenOddS.lean`: the odd `alpha` covering and excursion routing on top of `MuDiv_GenOddA`.
- `Proofs/MuDiv_GenOdd.lean`: the general upper bound for odd `alpha` (`exists_tour_gen_odd`), assembled from the excursion blocks.
- `Proofs/MuDiv_Gen.lean`: the general upper bound for all `d >= 2` (`exists_tour_gen`, `muDiv_le_gen`), by parity of `alpha`.

`Proofs/MuDiv_GenSeg.lean` also contains composite block definitions from the construction blueprint that the final proof does not use: `upGroup`, `spiralSector`, `spiralSector0`, `bottomOdd`, `excursionEven` and `excursionOdd`. None of the six names is referenced outside comments in `MuDiv_GenEven`, `MuDiv_GenOddA`, `MuDiv_GenOddS`, `MuDiv_GenOdd` or `MuDiv_Gen`. The even and odd layers use de-duplicated variants instead (suffix `T` in `MuDiv_GenEven`, suffix `O` in `MuDiv_GenOddA`).

**How the proof works.** The upper bounds are explicit Hamiltonian cycles. For `d = 1` the cycle at `n = a(2a + 1) + 1` is assembled from value segments (`MuDiv_UpperSeg`, `MuDiv_Upper`). For `alpha = 2` and `alpha = 3` the cycles at `n = 2(a + b) + d` and `n = 3(a + b) + d` are built in position coordinates modulo `a + b` (`MuDiv_UpperA2`, `MuDiv_UpperA3`). For general `alpha` and `d >= 2` the cycle is built sector by sector (`MuDiv_GenSeg`, `MuDiv_GenEven`, `MuDiv_GenOddA`, `MuDiv_GenOddS`, `MuDiv_GenOdd`, `MuDiv_Gen`); consecutive vertices differ by `a` or `b`, the vertex list is a permutation of `[0, n)`, and `isTour_of_listCycle` gives the tour. The lower bounds exclude tours below the stated sizes. A tour would give a 2-factor; the diagonal sweep identity (`Leaper_Bridge`) turns a 2-factor into an inequality for every weight function. The sign certificates in `MuDiv_LowerCert` and `MuDiv_LowerGen` have a positive gap, so the inequality fails and no 2-factor, hence no tour, exists below `a(2a + 1) + 1` for `d = 1` and below `alpha(a + b) + 1` for `d >= 2`.

Extra heartbeat settings in these modules (the default is 200000):

- `Proofs/MuDiv_GenOddA.lean:20`: `set_option maxHeartbeats 800000`
- `Proofs/MuDiv_GenOddS.lean:8`: `set_option maxHeartbeats 800000`
- `Proofs/MuDiv_LowerCert.lean:1836`: `set_option maxHeartbeats 1200000 in`
- `Proofs/MuDiv_UpperA3.lean:786`: `set_option maxHeartbeats 1600000 in`

## Advances in Combinatorics 2022:4: exceptional families of Beluhov's Conjecture 2 on leaper tours

Nikolai Beluhov, *Leaper Tours*, Advances in Combinatorics 2022:4 (arXiv:2104.13017). Section 3 of the paper defines the projection graph: for parameters `p` and `q`, the graph `(p, q, I)` has vertex set a finite interval `I` and edges between the vertices that differ by `p` or by `q`; when only the size `n = |I|` matters it writes `(p, q, n)`, with `I = [0, n-1]` for concreteness. A tour is a closed Hamiltonian cycle; the introduction of the paper does not count an empty sequence or a two-move back-and-forth as a tour, so a tour visits at least three cells. Let `muVar` be the smallest positive integer `n` such that `(a, b, n)` admits at least two distinct tours, and set `muVar = infinity` when no such `n` exists. Conjecture 2 there reads, verbatim: "The identity muVar = 2(a + b) holds for all pairs of parameters a and b with the exception of: (a) a = 1 and b = 2, when muVar = infinity; (b) a = 1 and b odd, when muVar = 2b; and (c) b - a = 1 and a >= 2, when muVar = 3(a + b)." [The paper prints mu, infinity and >= as mathematical symbols. In family (c), `3(a + b)` with `b = a + 1` is `3(2a + 1)`.]

**Answer for the exception families.** The three exception families (a), (b) and (c) all hold: `muVar 1 2 = infinity`; for odd `b >= 3`, `muVar 1 b = 2b`; and for `a >= 2`, `muVar a (a+1) = 3(2a+1)`. One further line of the row `a = 1` is also settled: for even `b >= 4`, `muVar 1 b = 2b + 2`, which agrees with the general formula `2(a+b)` at `a = 1`. The remaining case `a >= 2`, `b - a >= 2` is settled in the next section, so Conjecture 2 holds for all coprime pairs `0 < a < b`.

Lean definitions and statements (namespace `Leaper`; `Proofs/Leaper_Defs.lean` and `Proofs/Leaper_Main.lean`):

```lean
def piGraph (a b n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u.val + a = v.val ∨ u.val + b = v.val

def IsTour {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ p.edges.toFinset = E

noncomputable def muVar (a b : ℕ) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ n : ℕ, x = n ∧ ∃ E₁ E₂ : Finset (Sym2 (Fin n)),
    IsTour (piGraph a b n) E₁ ∧ IsTour (piGraph a b n) E₂ ∧ E₁ ≠ E₂}
```

```lean
theorem muVar_one_two : muVar 1 2 = ⊤

theorem muVar_one_odd (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    muVar 1 b = ((2 * b : ℕ) : WithTop ℕ)

theorem muVar_one_even (b : ℕ) (hb : 4 ≤ b) (heven : Even b) :
    muVar 1 b = ((2 * b + 2 : ℕ) : WithTop ℕ)

theorem muVar_self_add_one (a : ℕ) (ha : 2 ≤ a) :
    muVar a (a + 1) = ((3 * (2 * a + 1) : ℕ) : WithTop ℕ)

theorem muVar_exceptions :
    muVar 1 2 = ⊤ ∧
    (∀ b : ℕ, 3 ≤ b → Odd b → muVar 1 b = ((2 * b : ℕ) : WithTop ℕ)) ∧
    (∀ b : ℕ, 4 ≤ b → Even b →
      muVar 1 b = ((2 * b + 2 : ℕ) : WithTop ℕ)) ∧
    (∀ a : ℕ, 2 ≤ a →
      muVar a (a + 1) = ((3 * (2 * a + 1) : ℕ) : WithTop ℕ))
```

Here `IsTour` uses Mathlib's `Walk.IsHamiltonianCycle`, so a tour has at least three vertices, in agreement with the paper, which excludes degenerate cycles on at most two cells. The four theorems are assembled in `Proofs/Leaper_Main.lean` and collected in `muVar_exceptions`, checked by `Proofs/Check/Leaper.lean`.

The ten modules, in dependency order:

- `Proofs/Leaper_Defs.lean`: the projection graph `piGraph`, the tour predicate `IsTour`, the threshold `muVar`, and the adjacency unfolding `piGraph_adj`.
- `Proofs/Leaper_Bridge.lean`: from a tour edge set to degree counts (`degEqTwo_of_tour`), closed sets (`not_closed_of_tour`), and the indicator functions `indA` / `indB` with the sweep equations `row1_sweep_eq` (row `a = 1`) and `diag_sweep_eq` (diagonal `b = a + 1`).
- `Proofs/Leaper_ListCycle.lean`: the list builder `isTour_of_listCycle` (a vertex list with `List.IsChain` adjacency and a closing edge gives a tour), chain gluing across segment junctions (`isChain_append_of_adj`), and the distinguishing-edge criterion `tour_ne_of_mem_notMem`.
- `Proofs/Leaper_Row1.lean`: the row `a = 1` analysis. The alternating-sum forcing (`altSum_master`, `row1_odd_unique_below`, `row1_even_unique_below_2b`, `row1_even_unique_at_2b`, `row1_even_unique_at_2b1`), the constructions at the thresholds (`row1_odd_two_at`, `row1_even_two_at`, separated by the long edge `(b, 2b)`), and the `(1,2)` uniqueness induction (`one_two_unique_induction`, `muVar_one_two_aux`). It proves `muVar_one_odd_aux` and `muVar_one_even_aux`.
- `Proofs/Leaper_OneTwo.lean`: the case `(1,2)` as its own module: the forcing step `one_two_forced_step`, uniqueness `one_two_unique`, and `muVar_one_two_proof` that `muVar 1 2 = top`.
- `Proofs/Leaper_DiagEnds.lean`: family (c) at the ends. Lemma W (`diag_W_cases`) and its case A disconnection (`diag_W_caseA_not_tour`), the reflection `piGraph_reflIso` with `reflEdges`, Lemma W' by transport (`diag_Wprime_cases`, `diag_Wprime_tour_values`), and the forced block (`diag_forced_block`).
- `Proofs/Leaper_Diag2.lean`: family (c) at `a = 2`. The computable sweep `sweepFactors` with completeness (`sweep_go_complete`, `mem_sweepFactors_of_factor`) and soundness (`sweep_go_sound`), the kernel check `diag2_check`, uniqueness below the threshold (`diag2_unique_below`), the two tours at `n = 15` (`diag2_two_at`), and `muVar_two_three_aux`.
- `Proofs/Leaper_DiagBelow.lean`: family (c) below threshold for `a >= 3`. The `B2/B3` transfer table (`diag_B2_run`, `diag_B3_XX`, `diag_B3_XY`, `diag_B3_YX`, `diag_B3_YY`), uniqueness up to `s = 2a+1` (`diag_unique_le_s`), absence between `s` and `2s` (`diag_none_between_s_2s`), the three range kills (`diag_rangeA_kill`, `diag_rangeB_kill`, `diag_rangeC_kill_ge4`, plus `diag_rangeC_a3` and the `a = 4` truncation `diag_a4_truncation`), and uniqueness at `n = 2s` (`diag_unique_at_2s`), assembled in `diag_unique_below`.
- `Proofs/Leaper_DiagThresh.lean`: family (c) at the threshold `n = 3s = 6a+3` for `a >= 3`. The two explicit tours `T_turn` / `T_straight` from the segments `dSeg`, `mSeg`, `lSeg` (`turnVals`, `straightVals`), separated by the `a`-edge `(3a+1, 4a+1)` (`diag_two_at_threshold`, which is what `muVar_diag_aux` uses), and the forcing lemmas for the `(X,X)`, `(Y,Y)`, `(X,Y)`, `(Y,X)` families (`diagThresh_XX_tour` and `diagThresh_YY_tour` fix the membership of the separating edge, `diagThresh_XY_not_tour` and `diagThresh_YX_not_tour` exclude the mixed families, with truncations `diagThresh_a3_*` / `diagThresh_a4_*`). The exported `diagThresh_classify` in this module does not state that every tour is one of the two (its conclusion is a tautology); the classification is proved in `Leaper_DiagClassify`. The `a = 4` finite part below threshold is in `Leaper_DiagBelow` (`diag_rangeC_kill_ge4` together with `diag_a4_truncation` and `diag_rangeC_a3`).
- `Proofs/Leaper_Main.lean`: the four statements above (`muVar_one_two`, `muVar_one_odd`, `muVar_one_even`, `muVar_self_add_one`) and the conjunction `muVar_exceptions`.

**How the proof works.** A tour edge set is first reduced to indicator equations: in `Leaper_Bridge`, `degEqTwo_of_tour` says every vertex has degree two in the edge set, and `not_closed_of_tour` says no proper nonempty vertex set is closed under the edge set, while `row1_sweep_eq` and `diag_sweep_eq` write the degree condition at each vertex as an equation over the short-edge and long-edge indicators. For the row `a = 1`, the alternating-sum machinery (`altSum_master` and its corollaries) forces the indicator row from the left end: below `2b` there is at most one tour (`row1_odd_unique_below` for odd `b`; `row1_even_unique_below_2b` for even `b`). For odd `b >= 3` the threshold `n = 2b` carries two tours, the all-long tour and the perimeter tour (`row1_odd_two_at`), so `muVar 1 b = 2b`. For even `b >= 4` there is exactly one tour at `n = 2b` (the perimeter, `row1_even_unique_at_2b`) and exactly one at `n = 2b+1` (the all-long factor, `row1_even_unique_at_2b1`), and two at `n = 2b+2` (`row1_even_two_at`, separated by the long edge `(b, 2b)`), so `muVar 1 b = 2b + 2`. The case `(1,2)` is a left-to-right forcing induction (`one_two_unique_induction`, `one_two_forced_step`): the tour is unique for every `n >= 3`, so `muVar 1 2 = top`. For family (c) with `b = a+1`, Lemma W (`diag_W_cases`) splits every 2-factor at position `a` into cases A and B; case A disconnects (`diag_W_caseA_not_tour`), and Lemma W' is Lemma W transported by the reflection `reflEdges` (`diag_Wprime_cases`). Below the threshold `3s = 6a+3` for `a >= 3`, the `B2/B3` transfer table propagates the end data across the row, and the ranges are excluded in turn: at most one tour for `n <= s`, none for `s < n < 2s`, one at `n = 2s`, and none in the three ranges `4a+3 <= n <= 5a`, `5a+1 <= n <= 5a+3` and `5a+4 <= n <= 6a+2` (`diag_rangeA_kill`, `diag_rangeB_kill`, `diag_rangeC_kill_ge4`, with `diag_rangeC_a3` at `a = 3` and `diag_a4_truncation` at `a = 4`), assembled in `diag_unique_below`. At the threshold `n = 6a+3` the two listed tours `T_turn` and `T_straight` are tours (`diag_two_at_threshold`), separated by the `a`-edge `(3a+1, 4a+1)`, and every tour there is one of them (`diagThresh_classify_genuine` in `Leaper_DiagClassify`, built on the forcing lemmas `diagThresh_XX_tour`, `diagThresh_YY_tour`, `diagThresh_XY_not_tour`, `diagThresh_YX_not_tour`, the row lemmas `xx_row`, `yy_row` and `tour_common_tail`, and for `a = 2` the sweep completeness and the kernel check `diag2_check15`); the `a = 3` and `a = 4` truncations where the general ranges collide with low positions are isolated (`diagThresh_a3_*`, `diagThresh_a4_*`). The case `a = 2` is finite: the sweep `sweepFactors` enumerates all indicator rows, completeness and soundness are proved (`sweep_go_complete`, `sweep_go_sound`), and the kernel check `diag2_check` leaves at most one connected row for each `n < 15` and two tours at `n = 15` (`diag2_unique_below`, `diag2_two_at`, `muVar_two_three_aux`). `Leaper_Main` then reads off `muVar a (a+1) = 3(2a+1)` for `a >= 2` (`muVar_self_add_one`).

## Advances in Combinatorics 2022:4: Beluhov's Conjecture 2, the general case

Same setting as the previous section. For coprime `a, b` with `a >= 2` and `b - a >= 2`, put `s = a + b`. Then `muVar a b = 2s = 2(a + b)`: the graph `Pi(a, b, n)` has at most one tour for every `n < 2(a + b)`, and two different tours at `n = 2(a + b)`. Together with the exception families and the even-`b` row of the previous section, this settles Conjecture 2 for all coprime pairs `0 < a < b`.

Lean statements (namespace `Leaper`; `Proofs/Leaper_MuVarUp.lean`, `Proofs/Leaper_MuVarLowUniq.lean`, `Proofs/Leaper_Conj2.lean`):

```lean
theorem muVar_le_conj2 (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hcop : Nat.Coprime a b) :
    muVar a b ≤ ((2 * (a + b) : ℕ) : WithTop ℕ)

theorem conj2_unique_below (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (n : ℕ) (hn : n < 2 * (a + b)) (E₁ E₂ : Finset (Sym2 (Fin n)))
    (h₁ : IsTour (piGraph a b n) E₁) (h₂ : IsTour (piGraph a b n) E₂) : E₁ = E₂

theorem muVar_conj2 (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hcop : Nat.Coprime a b) :
    muVar a b = ((2 * (a + b) : ℕ) : WithTop ℕ)
```

`Proofs/Check/Leaper.lean` prints the axioms of `muVar_exceptions` and of these three theorems.

**Exactly two tours at the diagonal threshold.** `Proofs/Leaper_DiagClassify.lean` proves that for every `a >= 2` the graph `Pi(a, a+1, 6a+3)` has exactly two tours (for `a >= 3` via `diagThresh_tour_eq` and `diagThresh_exactly_two_tours`, for `a = 2` via `diag2_tour_eq` at `n = 15`):

```lean
theorem diagThresh_classify_genuine (ha : 2 ≤ a) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (6 * a + 3))),
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₁ ∧
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₂ ∧
      E₁ ≠ E₂ ∧ ∀ E : Finset (Sym2 (Fin (6 * a + 3))),
        IsTour (piGraph a (a + 1) (6 * a + 3)) E → E = E₁ ∨ E = E₂
```

This replaces an earlier description of `diagThresh_classify` in `Leaper_DiagThresh.lean` as a classification theorem; that lemma's conclusion is a tautology and certifies nothing (pointed out in a Hexagon moderation review, December 2026). The values of `muVar` never depended on it.

**Related work.** E. P. White, R. K. Guy and R. Scheidler, *Difference Necklaces*, arXiv:2006.15250 (2020), study the same graphs (their `G_{a,b}(n)` is `Pi(a, b, n)` and their necklaces are its tours). Their Theorem 2.6 gives at least `b - a` tours at `n = 2(a + b)` (the `k = 2` case), which yields the upper bounds `muVar a b <= 2(a + b)` and in the even row `muVar 1 b <= 2b + 2`, and their Section 3 counts the tours for `(1,2)`, `(1,3)`, `(2,3)` and `(1,4)` exactly, which gives `muVar 1 3 = 6`, `muVar 2 3 = 15` and `muVar 1 4 = 10` before us. The lower bounds (uniqueness below the thresholds) and the general formulas are not in their paper.

Files (four modules, 1172 lines, reusing `Leaper_Defs`, `Leaper_Bridge`, `Leaper_ListCycle` and Mathlib):

- `Proofs/Leaper_MuVarUp.lean`: the upper bound `muVar_le_conj2`. Two tours at `n = 2s` are built as vertex lists (`Llist`, `isTour_Llist`) and told apart by one edge.
- `Proofs/Leaper_MuVarLowRing.lean`: for `s <= n < 2s`, the windows `W x` (vertices congruent to `x` mod `s`), the residue maps `R x = x + a mod s` and `P`, the edge groups `B n x` between `W x` and `W (R x)`, their partition of the edge set (`B_partition`), the capacity `card_B` (at most 3 edges), saturation and occupation lemmas, and the degree identity `degree_sum`.
- `Proofs/Leaper_MuVarLowUniq.lean`: the group counts of a tour are forced (`spread`, `zero_unique`, `counts`, `same`), then the edges are forced vertex by vertex in natural order (`sweep`), giving `conj2_unique_below`.
- `Proofs/Leaper_Conj2.lean`: `muVar_conj2` from the two bounds via `le_muVar_of_unique_below`.

**How the proof works.** Upper bound: on `[0, s)` and on `[s, 2s)` the steps `+a mod s` give two copies of Beluhov's single cycle; delete one `a`-edge from each and join the two paths by the `b`-edges `(p, s + p - a)` and `(p + a, s + p)`. For `a <= p < b` this is a tour, and `p = a` and `p = a + 1` give different tours (they differ at the edge `(a, 2a)`). Uniqueness below `2s` (for `n <= s` it follows directly from the degrees): for `s < n < 2s` every residue window has one or two vertices, every edge joins two windows that are consecutive along the cycle `x -> x + a mod s`, and the tour degree condition gives `c(R⁻¹x) + c(x) = 2|W(x)|` for the number `c(x)` of tour edges between consecutive windows. Connectivity rules out empty groups, the parity then forces `c(x)` in `{1, 3}`, and a singleton window seeds the propagation, so `c` is the same for every tour; the edges themselves are then forced in natural order. No `native_decide` and no `maxHeartbeats` option are used.

## Advances in Combinatorics 2022:4: Beluhov's Conjecture 3 on unique tours at even alpha

Nikolai Beluhov, *Leaper Tours*, Advances in Combinatorics 2022:4 (arXiv:2104.13017). Section 10 of the paper renames the parameters `(a, b)` with `0 < a < b` and `gcd(a, b) = 1`, and writes `d = b - a` and `alpha = floor(b / d)`. The projection graph `Pi(a, b, n)` has vertex set `{0, ..., n-1}` and an edge `{u, v}` whenever `|u - v|` is `a` or `b`; a tour is a Hamiltonian cycle, counted as an edge set (`piGraph`, `IsTour`). Beluhov states Conjecture 3 in Section 10 as follows: "Suppose that 2a > b. Let d = b - a and alpha = floor(b/d). Suppose, furthermore, that alpha is even and that a mod d = b mod d > d/2. Then the projection graph (a, b, 2*alpha*b - d) admits a unique tour." [The paper prints alpha and the inequality signs as mathematical symbols. In the extracted text every alpha sign is missing; the size `2*alpha*b - d` is restored from the construction that follows the conjecture, which splits the vertex interval into blocks of sizes `2ka`, `d, ..., d`, `2ka` with `alpha = 2k`, and `4ka + (4k - 1)d = 2*alpha*b - d`.] The paper reports verification for the 60 admissible pairs with `d <= 10` and `alpha <= 8`.

**What is proved.** Conjecture 3 holds. Existence holds for every even `alpha` and does not need the condition `a mod d > d/2`: for `a < b < 2a` and `gcd(a, b) = 1`, the graph `Pi(a, b, 2*alpha*b - d)` with `d = b - a`, `alpha = b / d` even and `n = 2*alpha*b - d` has a tour (`exists_tour_conj3`). Uniqueness holds for every even `alpha` when `a mod d > d/2`: for `a < b < 2a`, `gcd(a, b) = 1`, `b / (b - a)` even and `b - a < 2 * (a % (b - a))`, the graph `Pi(a, b, 2*alpha*b - d)` has exactly one tour (`unique_tour_conj3`). The case `alpha = 2` is `unique_tour_k1` and the cases `alpha = 2k >= 4` are `unique_tour_K`; the two proofs are different. For `k = 2` the `k = 1` classification does not extend: at `(a, b) = (11, 14)` the graph `Pi(11, 14, 109)` has 35 two-factors, and the 34 other than the explicit tour are disconnected, so a completeness statement for the `k = 1` switch moves is false (a numerical observation, not formalized here). The proof for `alpha >= 4` uses a flow certificate and arcs instead (see below).

Lean definitions and statements (namespace `Leaper`; `Proofs/Conj3_Bk.lean`, `Proofs/Conj3_Main.lean`, `Proofs/Conj3U_Defs.lean`, `Proofs/Conj3U_Main.lean`, `Proofs/Conj3UK_Bits.lean`, `Proofs/Conj3UK_TightAll.lean`, `Proofs/Conj3_Unique.lean`):

```lean
structure Conj3Params (a b : ℕ) where
  d : ℕ
  α : ℕ
  r : ℕ
  k : ℕ
  n : ℕ
  hd   : d = b - a
  hα   : α = b / d
  hk   : α = 2 * k
  hk1  : 1 ≤ k
  hα2  : 2 ≤ α
  hb   : b = α * d + r
  ha   : a = (α - 1) * d + r
  hr   : r < d
  hcop : Nat.Coprime r d
  hn   : n = 2 * α * b - d
```

```lean
theorem exists_tour_conj3 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0) :
    ∃ E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E

theorem unique_tour_k1 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) (hk1 : b / (b - a) = 2) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E

theorem unique_tour_K (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) (hk4 : 4 ≤ b / (b - a)) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E

theorem unique_tour_conj3 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E
```

Here `2 * (b / (b - a)) * b - (b - a)` is `2*alpha*b - d`, and `b / (b - a) % 2 = 0` says that `alpha` is even. `unique_tour_k1` covers `alpha = 2`, `unique_tour_K` covers `alpha >= 4`, and `unique_tour_conj3` is the statement of the conjecture. In the uniqueness proof the explicit tour is given by its indicator table in `(d, r)` coordinates, with `a = d + r`, `b = 2d + r`, `n = 7d + 4r` (`Proofs/Conj3U_Defs.lean`):

```lean
def k1xE (d r v : ℕ) : ℕ :=
  if v < d + r then 1
  else if v < 2 * d + r then 0
  else if v < 2 * d + 2 * r then 0
  else if v < 3 * d + r then 0
  else if v < 3 * d + 2 * r then 1
  else if v < 5 * d + 2 * r then 0
  else if v < 5 * d + 3 * r then 1
  else if v < 6 * d + 3 * r then 1
  else 0

def IsK1Bits (d r : ℕ) (F : Finset (Sym2 (Fin (7 * d + 4 * r)))) (kk : ℕ → ℤ) : Prop :=
  ∀ v < 7 * d + 4 * r,
    ((indA F (d + r) v : ℤ) = (k1xE d r v : ℤ) + lagZ kk (2 * d + r) v + kk v) ∧
    ((indB F (2 * d + r) v : ℤ) = (k1yE d r v : ℤ) - lagZ kk (d + r) v - kk v)
```

For `alpha = 2k >= 4` the explicit tour is given by closed forms `kxE`, `kyE` in `(k, d, r)` with `a = (2k - 1)d + r`, `b = 2kd + r`, `n = 4kb - d` (`Proofs/Conj3UK_Defs.lean`), and the defect sequence satisfies (`Proofs/Conj3UK_Bits.lean`):

```lean
def lagZK (kk : ℕ → ℤ) (s v : ℕ) : ℤ :=
  if s ≤ v then kk (v - s) else 0

def IsKBits (k d r : ℕ) (F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d))))
    (kk : ℕ → ℤ) : Prop :=
  ∀ v < 4 * k * (2 * k * d + r) - d,
    ((indA F ((2 * k - 1) * d + r) v : ℤ) =
        (kxE k d r v : ℤ) + lagZK kk (2 * k * d + r) v + kk v) ∧
    ((indB F (2 * k * d + r) v : ℤ) =
        (kyE k d r v : ℤ) - lagZK kk ((2 * k - 1) * d + r) v - kk v)
```

The check files are `Proofs/Check/Conj3Exist.lean`, `Proofs/Check/Conj3U.lean` and `Proofs/Check/Conj3_Unique.lean` (`unique_tour_conj3`, `exists_tour_conj3`).

The eleven modules for existence and for `alpha = 2`, in dependency order:

- `Proofs/Conj3_Bk.lean`: the parameter structure `Conj3Params` and `conj3_facts`, the descending step `descentStep` / `bkDescent`, and the path system `bkLower` (for `j <= k`) and `bkPath` (with the reverse branch for `j > k`), with length, endpoint, nonempty, chain, bound and nodup facts (`bkPath_chain`, `bkPath_nodup`, `bkPath_mem_lt`, `bkPath_length`).
- `Proofs/Conj3_Seg.lean`: the covering account `bkPath_cover` / `bkPath_cover_k`, the translated segment `conj3LSeg` and its reflection `conj3RSeg`, their lengths and chain facts, the block start `dStart`, and the pencil difference `pencil_diff` across the seams.
- `Proofs/Conj3_Tour.lean`: the segment end positions `lSeg_last` / `rSeg_last`, the sum relocation `sum_range_neg_shift`, and the total lengths of the left and right copies (`lSeg_total`, `rSeg_even_total`).
- `Proofs/Conj3_Main.lean`: the sweep assembly `tourList`; `segOf_*` and `junction_*` for the segment order, `netN_coprime`, `image_affine`, `tourList_chain`, `tourList_lt`, `tourList_length`, `tourList_surj`, `tourList_head`, `tourList_getLast`, `tourList_close`, and `exists_tour_conj3`. The existence modules additionally import the existing `Proofs.Leaper_ListCycle` (`isTour_of_listCycle`) and, for `valRel2`, `Proofs.MuDiv_UpperA2` and `Proofs.MuDiv_GenSeg`.
- `Proofs/Conj3U_Defs.lean`: the `alpha = 2` indicators `k1xE` / `k1yE` (nine regions), the lag `lagZ`, the defects `k1dx` / `k1dy`, the bits predicate `IsK1Bits`, the parameter conversion `k1_param_eq`, the nine-region pattern lemmas `k1pat_R1` to `k1pat_R9`, and the table degree equation `k1tab_deg`.
- `Proofs/Conj3U_Bits.lean`: the defect degree equation `defect_eq`, existence of the defect sequence by the `x`-recursion alone (`kk_exists`), both bits equations (`bits_of_kk`), and the local rules `local_interior`, `local_truncB`, `local_R9`.
- `Proofs/Conj3U_Least.lean`: the least-index sign rule `least_sign` and the region split `least_cases` into the good families `P1`, `P2` and the bad families `C1`, `R6`, `NEG-R5`, `NEG-R8`.
- `Proofs/Conj3U_Good.lean`: the closed 4-cycles at good least indices (`good_P1_closed`, `good_P2_closed`) and equality of edge sets with the table indicators (`eq_of_kk_zero`).
- `Proofs/Conj3U_Bad.lean`: exclusion of the bad families `NEG-R8` (`neg_R8_excl`), `NEG-R5` (`neg_R5_excl`), `R6` (`r6_excl`) and the low branch of `C1` (`c1_low_excl`, `c1_common`).
- `Proofs/Conj3U_Tail.lean`: the `C1` tail relations `kk_zero_tail`, the odd case `c1_tail_odd_excl` and the even case `c1_tail_even_excl`, assembled in `c1_tail_excl` and `c1_excl`.
- `Proofs/Conj3U_Main.lean`: `kk_eq_zero_of_tour`, the indicator table of any tour `ind_table_of_tour`, two-tour equality `eq_tours_k1`, and `unique_tour_k1`.

The twenty-eight modules for `alpha >= 4` and the conjecture, in dependency order:

- `Proofs/Conj3UK_Defs.lean`: parameters for `alpha = 2k`, and the closed forms `kxE`, `kyE` of the explicit tour by region (`kxE_of_lt_J`, `kxE_of_D`, `kxE_of_R`).
- `Proofs/Conj3UK_Bits.lean`: the lag `lagZK`, the bits predicate `IsKBits`, the defect equation `kdefect_eq`, the defect sequence `kk_existsK` and both bits equations `bits_of_kkK`.
- `Proofs/Conj3UK_Cells.lean`: the cell positions `kcellA`, `kcellB` and the sign `keps`, the table values at bottom cells, the bottom conflict `kG7`, and G6 on the `A` side (`kG6_A`).
- `Proofs/Conj3UK_Arcs.lean`: the arc `Z_A(j, l)` (`kinZA`, `kZA`), its literal form (`kinZA_iff_lit`), and `karc_P` (the arc contains a vertex and misses a vertex).
- `Proofs/Conj3UK_ArcsG9A.lean`, `Proofs/Conj3UK_ArcsG9.lean`, `Proofs/Conj3UK_ArcsG9y.lean`: table values on slots crossing `Z_A` (`karc_G9x`, `kyE_cross_zero`, `karc_G9y`).
- `Proofs/Conj3UK_ArcsG10.lean`, `Proofs/Conj3UK_ArcsG10b.lean`: the `A` cells (`karc_G10A`) and the `B` cells (`karc_G10B`) whose slots cross `Z_A`.
- `Proofs/Conj3UK_Mirror.lean`, `Proofs/Conj3UK_ArcsB.lean`: symmetry of the explicit tour under the reflection `v ↦ n - 1 - v` (`kxE_mirror`, `kyE_mirror`) and the mirrored arc `Z_B` (`karcB_G9x`, `karcB_G9y`, `karcB_G10_same`, `karcB_G10_opp`).
- `Proofs/Conj3UK_Tail.lean`: vanishing of the defect on the tail `[Qb, n)` with `Qb = (4k - 2)b` (`kk_tail_zero`), and G6 on the `B` side (`kG6_B`).
- `Proofs/Conj3UK_Flow.lean`, `Proofs/Conj3UK_FlowTail.lean`: moves, row weights and the flow bound along a ranked certificate with tail exits (`kflow_bound_of_rank_tail`).
- `Proofs/Conj3UK_FlowTab.lean`: block coordinates, the 38-row certificate table (`kSRowT`, `kPBpT`, the move `kmvT`, the rank `krhoT`, the bound `kwantT`), legality and rank decrease (`kT_leg`, `kT_rho`), and G5 from the per-row tightness `kTabTight` (`kG5_of_tab`).
- `Proofs/Conj3UK_Close.lean`, `Proofs/Conj3UK_CloseA.lean`, `Proofs/Conj3UK_CloseB.lean`: up-closure to the bottom row (`kup_A`, `kup_B`), closure from slots (`kclosed_of_slots`), and G11 (`kG11_A`, `kG11_B`).
- `Proofs/Conj3UK_G12.lean`: `kk_zero_of_tourK`, the indicator table of any tour `kind_table_of_tour`, and two-tour equality `keq_tours`.
- `Proofs/Conj3UK_TightDefs.lean`, `Proofs/Conj3UK_TightSBm.lean`, `Proofs/Conj3UK_TightSAm.lean`, `Proofs/Conj3UK_TightPBp.lean`, `Proofs/Conj3UK_TightApLo.lean`, `Proofs/Conj3UK_TightApHi.lean`: per-row tightness split by the chosen move (`kTabTight_of_parts`, `kTight_SBm`, `kTight_SAm`, `kTight_PBp`, `kTight_ApLo`, `kTight_ApHi`).
- `Proofs/Conj3UK_Uniq.lean`: `unique_tour_K_of_tight`.
- `Proofs/Conj3UK_TightAll.lean`: `kTabTight_all` and `unique_tour_K`.
- `Proofs/Conj3_Unique.lean`: `unique_tour_conj3`.

The modules `Conj3UK_*` rename the two helper lemmas of `Conj3UK_Bits` to `kindA_zero_of_ge` and `kindB_zero_of_ge`, so that they can be imported together with `Conj3U_Defs`.

**How the proof works.** Existence is proved by a vertex order rather than an edge set. For `alpha = 2k` the paper's construction places a translated copy of the path system `B_k` at one end of `[0, n)` and a reflected copy at the other, joined by pencils across the `2k - 1` middle `d`-blocks. `Conj3_Bk` builds the abstract `B_k` paths as lists by a descent step and its two-edge extensions and proves their endpoints and no repetitions; `Conj3_Seg` and `Conj3_Tour` account for every block and for the segment lengths and seam differences. `Conj3_Main` concatenates `2k` segments per sweep into `tourList`; one sweep shifts the source position by `netN`, congruent to `(-1)^{k+1} r` modulo `d` (`netN_coprime`), so the `d` sweeps visit every position of every segment exactly once. The list has length `n` (`tourList_length`) and contains every value below `n` (`tourList_surj`), hence is nodup; adjacent vertices differ by `a` or `b` (`tourList_chain`) and the last-to-first seam is an edge (`tourList_close`), so `isTour_of_listCycle` yields `exists_tour_conj3`. Uniqueness at `alpha = 2` is a sweep over `Z`. Writing `d = b - a`, `r = a % d`, `a = d + r`, `b = 2d + r`, `n = 7d + 4r` (`k1_param_eq`), the defects of any 2-factor `F` against the indicator table of the explicit tour satisfy the degree equation `defect_eq` (`Conj3U_Bits`), which defines the defect sequence `kk` by the `x`-recursion alone (`kk_exists`, a fuel recursion in place of the paper's `Z[z]` factorisation); `bits_of_kk` then gives both bits equations `IsK1Bits`. If `kk` is not identically zero, let `s` be its least nonzero index. For a tour `F` (so `F` has no proper nonempty closed vertex set, `not_closed_of_tour`), `least_sign` and `least_cases` (`Conj3U_Least`) force `kk s = 1` with table pattern `(0, 1)` or `kk s = -1` with `(1, 0)` and place `s` in one of six regions: the good families `P1`, `P2` and the bad families `C1`, `R6`, `NEG-R5`, `NEG-R8`. In `P1` and `P2` the local rules show that the 4-cycle cut out at `s` is closed under the edges of `F` (`good_P1_closed`, `good_P2_closed`), contradicting `not_closed_of_tour`. In the bad families the local rules at concrete positions propagate forced values of `kk` until two of them collide (`neg_R8_excl`, `neg_R5_excl`, `r6_excl` in `Conj3U_Bad`, `c1_low_excl` for the low branch of `C1`). In `Conj3U_Tail` the tail relations beyond `6d + 3r = n - a` and `5d + 3r = n - a - d` give, for the remaining `C1` branch `kk (s + d) = 1`, either a collision of propagated values or a period and antiperiod of `kk` on the end of `[0, n)` that force `kk` to vanish there (`kk_zero_tail`); both parities of `d` are handled (`c1_tail_odd_excl`, `c1_tail_even_excl`), assembled in `c1_tail_excl` and `c1_excl`. Hence `kk = 0` for every tour (`kk_eq_zero_of_tour`), every tour has the table indicators (`ind_table_of_tour`), and two tours are equal (`eq_tours_k1`); the existence half of `unique_tour_k1` is `exists_tour_conj3`.

Uniqueness for `alpha = 2k >= 4` (`a = (2k - 1)d + r`, `b = 2kd + r`, `n = 4kb - d`, `r > d/2`) starts the same way: the defects of a tour `F` against the explicit tour give a sequence `kk` with both bits equations (`IsKBits`), and `F` equals the explicit tour when `kk = 0`. The proof that `kk = 0` has four steps. G5 (`kG5Prop`): `kk` vanishes off the cells `A(t, j, l)` and `B(t, j, l)` and takes the value `0` or `eps(t)` on them. This is a flow argument. `kk` vanishes on the tail `[Qb, n)` (`kk_tail_zero`); on each state `(w, c)` with `w < Qb` and `c = ±1` a 38-row table picks one of the four moves `w ± a`, `w ± b`; the moves are legal, the rank `krhoT` decreases along them, and the closed-form bound `kwantT` is tight on every row (`kTabTight_all`), which gives G5 (`kG5_of_tab`). G6 and G7: a cell with `kk = eps(t)` forces `kk = eps(t + 1)` at its two children (`kG6_A`, `kG6_B`), so a nonzero cell propagates to the bottom row `t = 2k - 1` (`kup_A`, `kup_B`), and a bottom `A` cell and a bottom `B` cell in paired positions cannot both carry `1` (`kG7`). G9 to G11: take the bottom cell of largest index `j` with `kk = 1`. Every slot that crosses its arc `Z_A(j, l)`, or the mirrored arc `Z_B(j, l)` when the cell is a `B` cell, carries no edge of `F`: the table values on crossing slots are known (`karc_G9x`, `karc_G9y`), and the cells crossing the arc carry `kk = 0` apart from the chosen one (`karc_G10A`, `karc_G10B` with G5 to G7 and the maximality of `j`). So the arc is closed under the edges of `F` (`kG11_A`, `kG11_B`); it contains a vertex and misses a vertex (`karc_P`), which contradicts `not_closed_of_tour`. Hence no bottom cell carries `kk = 1`, so `kk = 0` (`kk_zero_of_tourK`), two tours are equal (`keq_tours`), and with `exists_tour_conj3` this gives `unique_tour_K`. `unique_tour_conj3` uses `unique_tour_k1` for `alpha = 2` and `unique_tour_K` for `alpha >= 4`.

## Leaper Tours beyond Conjecture 3: the number of tours for alpha = 2 and a mod d < d/2

Same setting as the Conjecture 3 section above: `d = b - a`, `alpha = floor(b / d)`, `r = a mod d`. Conjecture 3 assumes `r > d/2`, where the tour of `Pi(a, b, 2*alpha*b - d)` is unique. For `alpha = 2` and `r < d/2` the graph has more than one tour, and we count them exactly. Write `a = d + r`, `b = 2d + r`, `n = 2*alpha*b - d = 7d + 4r` and `T = d - 2r`. The tours correspond one to one with the sets `S` of integers in `[0, T)` that contain no two elements differing by `r`. Their number is the product over the residues `c mod r` of `Fib(L_c + 2)`, where `L_c` is the number of `s < T` with `s = c mod r`. With `T = q r + t` (`0 <= t < r`) this is `Fib(q + 3)^t * Fib(q + 2)^(r - t)`. For example, `(a, b) = (9, 16)` has 6 tours and `(15, 28)` has 104. The boundary case `2r = d` (only `(a, b) = (3, 5)`) has 2 tours and is excluded.

Lean statement (namespace `Leaper`; `Proofs/Conj3V_Main.lean`):

```lean
theorem tour_count_k1 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (h2 : b / (b - a) = 2)
    (hr : 2 * (a % (b - a)) < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = Nat.fib ((b - a - 2 * (a % (b - a))) / (a % (b - a)) + 3)
          ^ ((b - a - 2 * (a % (b - a))) % (a % (b - a)))
        * Nat.fib ((b - a - 2 * (a % (b - a))) / (a % (b - a)) + 2)
          ^ (a % (b - a) - (b - a - 2 * (a % (b - a))) % (a % (b - a)))
```

The left side is the number of tour edge sets (`Set.ncard`). The check file is `Proofs/Check/Conj3V_Main.lean`; every module also has its own check file `Proofs/Check/Conj3V_<name>.lean`.

Files (seven modules, 1449 lines, reusing `Leaper_*`, `Conj3_Main`, `Conj3U_*` and `Conj3UK_G12`):

- `Proofs/Conj3V_Bits.lean`: the table degree equation and the two bits equations of the `alpha = 2` chain without the hypothesis `d < 2r` (`k1tab_deg'`, `defect_eq'`, `bits_of_kk'`).
- `Proofs/Conj3V_Count.lean`: the independent sets `indepSets T r` of the graph on `[0, T)` with edges `s ~ s + r`, their count as a product of Fibonacci numbers (`indepSets_card`) and the closed form (`indepSets_card_closed`).
- `Proofs/Conj3V_Class.lean`: classification of the defect sequence of a 2-factor (`T2_class`): either it is a clean word (zero off `[a, a + m)` and `[2a, 2a + m)`, `m = d - r`, with values in `{0, 1}` and never `1` at both `a + j` and `2a + j`), or `r = 1`, `d` is even and the tail carries an alternating mode.
- `Proofs/Conj3V_Ghost.lean`: the alternating mode forces one explicit 2-factor, which is not a tour because a 14-vertex set is closed (`T2_force_ghost`, `T2_ghost_not_tour`); hence every tour has a clean word (`tour_clean`).
- `Proofs/Conj3V_Unpaired.lean`: an unpaired letter gives a closed 4-vertex set, so the word of a tour is paired (`tour_paired`); the starts of the pairs form an independent set, and the map from tours is injective (`tourStarts_injective`, `tour_count_k1_le`).
- `Proofs/Conj3V_Switch.lean`: for every independent set an explicit vertex list of a tour, built from seven-vertex blocks with a local rearrangement at each start, and injectivity (`sw_injective`, `tour_count_k1_ge`).
- `Proofs/Conj3V_Main.lean`: `tour_count_k1`, from the two bounds, `indepSets_card_closed` and the parameter conversion `k1_param_eq`.

**How the proof works.** As for Conjecture 3, a tour `F` is compared with the explicit tour through its defect sequence `kk`, which satisfies the bits equations (`IsK1Bits`). On the tail `[4d + 2r, n)` the bits equations say `kk(v + a) = -kk(v)` and `kk(v + b) = -kk(v)` along the cycle of residues generated by `a` modulo `a + b`, which has full length because `gcd(a, a + b) = gcd(r, d) = 1`; so the tail is zero for odd `d` and alternating for even `d`. A two-sided squeeze then propagates zeros downwards: on `[3d + r, 4d + 2r)` the equation at `v + a` gives `kk(v)` in `{0, 1}` and the equation at `v + b` gives `kk(v)` in `{-1, 0}`. The head of the table leaves exactly the clean words. An unpaired letter closes a 4-cycle and cannot occur in a tour; paired letters correspond to independent sets; and each independent set is realized by a tour. Three proofs use a scoped `set_option maxHeartbeats` (`Conj3V_Ghost`, twice, and `tour_paired` in `Conj3V_Unpaired`). No `native_decide` is used.

## Leaper Tours beyond Conjecture 3: the number of tours for alpha = 3

Same setting as the Conjecture 3 section above: `d = b - a`, `alpha = floor(b / d)`, `r = a mod d`. For `alpha = 3` write `a = 2d + r`, `b = 3d + r`, `n = 2*alpha*b - d = 6b - d`, and `d - r = q r + t` with `0 <= t < r`. For coprime `a < b` with `d > 2` the graph `Pi(a, b, n)` has exactly `g3(q + 1)^t * g3(q)^(r - t)` tours, where `g3(0) = 1`, `g3(1) = 3` and `g3(h + 2) = 4 g3(h + 1) + 6 g3(h)` (1, 3, 18, 90, 468, ...). When `2r > d` this is `3^(d - r)`. For example, `(a, b) = (7, 10)` has 18 tours. The two pairs with `alpha = 3` and `d <= 2`, `(2, 3)` with 4 tours and `(5, 7)` with 5 tours, are excluded by the hypothesis `d > 2`.

Lean statement (namespace `Leaper`; `Proofs/Conj3W_Main.lean`):

```lean
theorem tour_count_a3 (a b : ℕ) (hcop : Nat.Coprime a b)
    (h3 : b / (b - a) = 3) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = g3 ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * g3 ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a)))
```

The left side is the number of tour edge sets (`Set.ncard`). The check file is `Proofs/Check/Conj3W_Main.lean`.

Files (sixteen modules, 3276 lines, reusing `Leaper_Defs`, `Leaper_Bridge` and Mathlib):

- `Proofs/Conj3W_Defs.lean`: `g3`, the paired recurrence (`w3_step`), the parameter conversion (`w3_param_eq`) and the case `2r > d` (`w3_large_r`).
- `Proofs/Conj3W_Cols.lean`: column coordinates `v = u + (a + b) i`, the step `u -> u + a mod (a + b)` with its carry, column heights, and the first return to `[0, d)` after 5 or 7 steps (`w3_first`).
- `Proofs/Conj3W_Model.lean`: letters (ten for a short segment S, one for a long segment B), words on `[0, d)`, their shape and legality (`w3Legal`), the port types of a letter and the edge masks of each letter.
- `Proofs/Conj3W_Chain.lean`: the chains `j, j + r, j + 2r, ...` of a word (`w3_bound`, `w3_partition`) and the number of legal letter strings on a chain of length `h`, which is `g3(h)` (`w3_chain_card`).
- `Proofs/Conj3W_Count.lean`: a legal word is the same as a legal string on every chain (`w3_split`), so the number of legal words is the formula (`w3_count`).
- `Proofs/Conj3W_Local.lean`: finite tables checked by `decide`: the column-by-column degree states (`w3_rows`, `w3_enum`), the return states (`w3_return`), the letters as the fillings of a shifted segment (`w3_letters`, `w3_masks_inj`), and the colourings of a letter compatible with its edges (`w3_ports`, `w3_extend`, `w3_ghost`).
- `Proofs/Conj3W_Edges.lean`: orientation of edges (`w3_orient`), column templates of the segments (`w3_template`), source columns (`w3_sources`), the orbit of `r` modulo `d` (`w3_orbit`), layers (`w3_layer`) and the degree of a vertex split into incoming and outgoing edges (`w3_degree`).
- `Proofs/Conj3W_Graph.lean`: the predicates shared by the next modules (`w3Rep`, `w3I`, `w3Two`, `w3Mono`).
- `Proofs/Conj3W_Cycle.lean`: an edge set is a tour iff it is a 2-factor and every 2-colouring that is constant along its edges is constant (`w3_cycle_iff`, `w3_cycle`).
- `Proofs/Conj3W_Masks.lean`: an edge set read column by column as masks (`w3_read_exists`, `w3_read_unique`), the runs of degree states along the templates (`w3_runs`, `w3_shift_runs`) and the masks of a word (`w3_rep_reads`).
- `Proofs/Conj3W_Color.lean`: colourings constant along the edges versus local colourings glued along the cuts (`w3_color`).
- `Proofs/Conj3W_Join.lean`: the edge set of a word is connected iff the word is legal (`w3_join`).
- `Proofs/Conj3W_Codec.lean`: 2-factors whose cuts carry one edge per layer correspond to words (`w3_decode`, `w3_encode`).
- `Proofs/Conj3W_Ghost.lean`: every cut of a tour carries one edge per layer (`w3_noGhost`).
- `Proofs/Conj3W_Glue.lean`: tours correspond to legal words (`w3_bij`).
- `Proofs/Conj3W_Main.lean`: `tour_count_a3`.

**How the proof works.** Every edge joins column `u` to column `u + a mod (a + b)`, so the columns form one cycle. Walking along it from a column in `[0, d)`, the next column in `[0, d)` is `u + r mod d`, reached after 5 steps (a short segment S) or 7 steps (a long segment B). After shifting each cut to the start of the segment, the degree states of a 2-factor at the cuts sum to 3 everywhere or alternate between 2 and 4. In a tour they are 3 everywhere: in the alternating case each state of sum 2 starts an S segment whose second step carries no edge, and colouring the stretch between two consecutive such points gives a colouring constant along the edges that is not constant. With all cut states equal to `[1, 1, 1]` the filling of each segment is a letter: one for B and ten for S. The 2-factor is connected iff the port types of consecutive letters (two types, `12` and `01`) are compatible. The positions `x, x + r, x + 2r, ...` form chains that end at a B, and the transfer matrix `[[3, 3], [3, 1]]` on the port types gives `g3(h)` legal strings on a chain of length `h`. One proof uses a scoped `set_option maxRecDepth 8192` (in `Conj3W_Local`). No `native_decide` and no `maxHeartbeats` option are used.

## Leaper Tours beyond Conjecture 3: the number of tours for alpha = 4

Same setting as the alpha = 3 section above. For `alpha = 4` write `a = 3d + r`, `b = 4d + r`, `n = 2*alpha*b - d = 8b - d`, and `d - r = q r + t` with `0 <= t < r`. For coprime `a < b` with `d > 2` the graph `Pi(a, b, n)` has exactly `g4(q + 1)^t * g4(q)^(r - t)` tours, where `g4(0) = 1`, `g4(1) = 1`, `g4(2) = 28` and `g4(h + 3) = 7 g4(h + 2) + 23 g4(h + 1) - 20 g4(h)` (1, 1, 28, 199, 2017, 18136, ...). When `2r > d` the graph has exactly one tour. For example, `(a, b) = (10, 13)` has 28 tours and `(13, 17)` has 199. The two pairs with `alpha = 4` and `d <= 2`, `(3, 4)` and `(7, 9)`, have 7 tours each and are excluded by the hypothesis `d > 2`.

Lean statement (namespace `Leaper`; `Proofs/Conj4W_Main.lean`):

```lean
theorem tour_count_a4 (a b : ℕ) (hcop : Nat.Coprime a b)
    (h4 : b / (b - a) = 4) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = g4 ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * g4 ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a)))
```

The left side is the number of tour edge sets (`Set.ncard`). The check file is `Proofs/Check/Conj4W_Main.lean`.

Files (sixteen modules, 4350 lines, reusing `Leaper_Defs`, `Leaper_Bridge`, `Conj3W_Cycle` and Mathlib; the module structure follows the alpha = 3 proof):

- `Proofs/Conj4W_Defs.lean`: `g4`, the transfer recurrence on port types (`w4State`, `w4_step`), the parameter conversion (`w4_param_eq`) and the case `2r > d` (`w4_large_r`).
- `Proofs/Conj4W_Cols.lean`: column coordinates `v = u + (a + b) i`, the step `u -> u + a mod (a + b)` with its carry, column heights, and the first return to `[0, d)` after 7 or 9 steps (`w4_first`).
- `Proofs/Conj4W_Model.lean`: letters (35 for a short segment S, one for a long segment B), words on `[0, d)`, their shape and legality (`w4Legal`), the four port types of a letter with the compatibility `w4Compat`, and the edge masks of each letter.
- `Proofs/Conj4W_Chain.lean`: the chains `j, j + r, j + 2r, ...` of a word (`w4_bound`, `w4_partition`) and the number of legal letter strings on a chain of length `h`, which is `g4(h)` (`w4_chain_card`).
- `Proofs/Conj4W_Count.lean`: a legal word is the same as a legal string on every chain (`w4_split`), so the number of legal words is the formula (`w4_count`).
- `Proofs/Conj4W_Local.lean`: finite tables checked by `decide`: the column-by-column degree states (`w4_rows`, `w4_enum`), the return states (`w4_return`, from 54 per-state tables), the letters as the fillings of a shifted segment (`w4_letters`, `w4_masks_inj`), and the colourings of a letter compatible with its edges (`w4_ports`, `w4_extend`).
- `Proofs/Conj4W_Edges.lean`: orientation of edges (`w4_orient`), column templates of the segments (`w4_template`), source columns (`w4_sources`), the orbit of `r` modulo `d` (`w4_orbit`), layers (`w4_layer`) and the degree of a vertex split into incoming and outgoing edges (`w4_degree`).
- `Proofs/Conj4W_Graph.lean`: the predicates shared by the next modules (`w4RepE`, `w4I`, `w4Two`, `w4Mono`).
- `Proofs/Conj4W_Cycle.lean`: an edge set is a tour iff it is a 2-factor and every 2-colouring that is constant along its edges is constant (`w4_cycle`).
- `Proofs/Conj4W_Masks.lean`: an edge set read column by column as masks (`w4_read_exists`, `w4_read_unique`), the runs of degree states along the templates (`w4_runs`, `w4_shift_runs`) and the masks of a word (`w4_rep_reads`).
- `Proofs/Conj4W_Color.lean`: colourings constant along the edges versus local colourings glued along the cuts (`w4_color`); inside a letter, path certificates checked by `decide +kernel` connect every cell to a port.
- `Proofs/Conj4W_Join.lean`: the edge set of a word is connected iff the word is legal (`w4_join`).
- `Proofs/Conj4W_Codec.lean`: 2-factors whose cuts carry one edge per layer correspond to words (`w4_decode`, `w4_encode`).
- `Proofs/Conj4W_Ghost.lean`: every cut of a tour carries one edge per layer (`w4_noGhost`).
- `Proofs/Conj4W_Glue.lean`: tours correspond to legal words (`w4_bij`).
- `Proofs/Conj4W_Main.lean`: `tour_count_a4`.

**How the proof works.** As for alpha = 3, the columns form one cycle under `u -> u + a mod (a + b)`, and from a column `x` in `[0, d)` the next column in `[0, d)` is `x + r mod d`, reached after 7 steps (S) or 9 steps (B). The cuts are taken at column `x + d` and have five layers. The degree states of a 2-factor at the returns sum to 3 everywhere or alternate between 2 and 4; in a tour they are 3 everywhere, by the same colouring argument as for alpha = 3, so every cut state is `[1, 1, 1, 1, 1]`. The filling of each segment is then a letter: one for B and 35 for S. The 2-factor is connected iff consecutive letters have compatible port types (four types; type `i` on the right is compatible with type `i + 2 mod 4` on the left). The chains `x, x + r, x + 2r, ...` end at a B, and the transfer recurrence on the port types gives `g4(h)` legal strings on a chain of length `h`. Sixty-one proofs in `Conj4W_Local` use a scoped `set_option maxRecDepth 8192`. No `native_decide` and no `maxHeartbeats` option are used.

## Leaper Tours beyond Conjecture 3: the number of tours for alpha = 5

Same setting as the alpha = 3 and alpha = 4 sections above. For `alpha = 5` write `a = 4d + r`, `b = 5d + r`, `n = 2*alpha*b - d = 10b - d`, and `d - r = q r + t` with `0 <= t < r`. For coprime `a < b` with `d > 2` the graph `Pi(a, b, n)` has exactly `g5(q + 1)^t * g5(q)^(r - t)` tours, where `g5(0) = 1`, `g5(1) = 5`, `g5(2) = 325` and `g5(h + 3) = 26 g5(h + 2) + 225 g5(h + 1) - 350 g5(h)` (1, 5, 325, 9225, 311225, ...). When `2r > d` this is `5^(d - r)`. For example, `(a, b) = (13, 16)` has 325 tours and `(17, 21)` has 9225. The two pairs with `alpha = 5` and `d <= 2`, `(4, 5)` with 26 tours and `(9, 11)` with 9 tours, are excluded by the hypothesis `d > 2`.

Lean statement (namespace `Leaper`; `Proofs/Conj5W_Main.lean`):

```lean
theorem tour_count_a5 (a b : ℕ) (hcop : Nat.Coprime a b)
    (h5 : b / (b - a) = 5) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = g5 ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * g5 ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a)))
```

The left side is the number of tour edge sets (`Set.ncard`). The check file is `Proofs/Check/Conj5W_Main.lean`.

Files (22 modules, 5085 lines, reusing `Leaper_Defs`, `Leaper_Bridge`, `Conj3W_Cycle` and Mathlib). The structure follows the alpha = 4 proof; the finite return table is split over six modules so that each kernel check stays small:

- `Proofs/Conj5W_Defs.lean`: `g5`, the transfer recurrence (`w5State`, `w5_step`), `w5_param_eq`, `w5_large_r`.
- `Proofs/Conj5W_Cols.lean`: columns, heights, the walk (`w5_col_vals`) and the first return to `[0, d)` after 9 or 11 steps (`w5_first`).
- `Proofs/Conj5W_Model.lean`: 126 letters for a short segment S and one for a long segment B (`Fin 127`), words, shape, legality (`w5Legal`), the four port types (`w5Left`, `w5Right`, `w5Compat`), step lists, the shifted cut and the letter masks.
- `Proofs/Conj5W_Chain.lean`, `Proofs/Conj5W_Count.lean`: chains (`w5_chain_card`: `g5(h)` legal strings on a chain of length `h`), the split into chains (`w5_split`) and the count of legal words (`w5_count`).
- `Proofs/Conj5W_Local.lean`: column-by-column degree states and the letters as the fillings of a shifted segment (`w5_letters`, `w5_masks_inj`).
- `Proofs/Conj5W_Routes.lean`, `Proofs/Conj5W_ReturnBase.lean`, `Proofs/Conj5W_ReturnF.lean`, `Proofs/Conj5W_ReturnT.lean`, `Proofs/Conj5W_Return.lean`: the return table over the unshifted segments (`w5_return`: totals add to 6, a total 2 forces a short segment whose second mask is empty, a total 3 gives the all-one cut), checked by start state and total, layer by layer, in 94 and 112 `decide +kernel` pieces.
- `Proofs/Conj5W_Extend.lean`: port pairings of a letter and their extension to the segment (`w5_ports`, `w5_extend`).
- `Proofs/Conj5W_Edges.lean`, `Proofs/Conj5W_Graph.lean`: orientation, templates, source columns, layers, degrees and the shared predicates (`w5RepE`, `w5I`, `w5Two`, `w5Mono`).
- `Proofs/Conj5W_Cycle.lean`, `Proofs/Conj5W_Masks.lean`, `Proofs/Conj5W_Color.lean`, `Proofs/Conj5W_Join.lean`, `Proofs/Conj5W_Codec.lean`, `Proofs/Conj5W_Ghost.lean`, `Proofs/Conj5W_Glue.lean`: cycle criterion, readings and runs, patched colourings, connectivity iff legality (`w5_join`), decoding and encoding, no ghost in a tour (`w5_noGhost`), tours correspond to legal words (`w5_bij`).
- `Proofs/Conj5W_Main.lean`: `tour_count_a5`.

**How the proof works.** As for alpha = 4: from a column `x` in `[0, d)` the next column in `[0, d)` is `x + r mod d`, reached after 9 steps (S) or 11 steps (B); the cut is moved three columns forward and has five levels. The return totals add to 6 along the residue cycle, and in a tour they are 3 everywhere, so every cut state is `[1, 1, 1, 1, 1]` and the filling of each segment is a letter (126 for S, one for B). The port types and their compatibility are those of alpha = 4, and the merged transfer matrix `[[20, 5, 10], [10, 1, 10], [20, 10, 5]]` gives `g5(h)` legal strings on a chain of length `h`. `Conj5W_Chain` uses one scoped `set_option maxRecDepth 4096`. No `native_decide` and no `maxHeartbeats` option are used.

## Leaper tours for general alpha >= 2

Same setting as the sections above: `a = (A-1)d + r` and `b = Ad + r` with `0 <= r < d`, where `A = b / (b - a)` is the parameter `alpha`, `n = 2*A*b - d`, and `d - r = q r + t` with `0 <= t < r`. For coprime `a < b`, `A >= 2` and `d > 2`, the graph `Pi(a, b, n)` has exactly `gA(A, q + 1)^t * gA(A, q)^(r - t)` tours, where `gA(A, h)` is defined in `Proofs/ConjAW_Spec.lean` by the pairing transfer (`advance`, `weights`), not by a fixed recurrence. This subsumes the alpha = 3, 4, 5 counts above: `gA(3, ·)`, `gA(4, ·)` and `gA(5, ·)` reproduce `g3`, `g4` and `g5` (see `table3`, `table4`, `table5` in `ConjAW_Spec`).

Lean statement (namespace `Leaper`; `Proofs/ConjAW_Main.lean`):

```lean
theorem tour_count_general (a b : ℕ) (hcop : Nat.Coprime a b)
    (hA : 2 ≤ b / (b - a)) (hd : 2 < b - a) :
    {E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))) |
        IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E}.ncard
      = gA (b / (b - a)) ((b - a - a % (b - a)) / (a % (b - a)) + 1)
          ^ ((b - a - a % (b - a)) % (a % (b - a)))
        * gA (b / (b - a)) ((b - a - a % (b - a)) / (a % (b - a)))
          ^ (a % (b - a) - (b - a - a % (b - a)) % (a % (b - a)))
```

The left side is the number of tour edge sets (`Set.ncard`). The check file is `Proofs/Check/ConjAW_Main.lean`, with seven `#print axioms` checks: `Leaper.tour_count_general`, `ConjAW.tour_words`, `ConjAW.gA_zero`, `ConjAW.large_r`, `ConjAW.joinW`, `ConjAW.extendW` and `ConjAW.routeExistsW`.

Files (41 modules, 23426 lines; 42 files, 23435 lines including the check file, reusing `Leaper_Defs`, `Leaper_Bridge`, `Conj3W_Cycle` and narrow Mathlib imports):

- `Proofs/ConjAW_Defs.lean`, `Proofs/ConjAW_Spec.lean`, `Proofs/ConjAW_DefsG.lean`: the general-alpha definitions (column heights `Lvec`, carries and parity quantities `tK`/`vK`/`nK`, block bounds, the step spec and its six regimes), the frozen specification layer (`gA` by the pairing transfer, the sanity tables `table2` to `table5`), and the parameter substitution (`param_eq`, `gA_zero`, `large_r`).
- `Proofs/ConjAW_Cols.lean`, `Proofs/ConjAW_Model.lean`, `Proofs/ConjAW_Edges.lean`, `Proofs/ConjAW_Graph.lean`, `Proofs/ConjAW_Cycle.lean`: column coordinates, heights and the first return to `[0, d)` after a short or a long step; the letter model (`isS`, `letterB`, `WordW`, `shapeW`, `legalW`); edge orientation, templates and degrees; the graphs and the representation relation; the cycle criterion for arbitrary `A` (via `Conj3W_Cycle`).
- `Proofs/ConjAW_Boxes.lean`, `Proofs/ConjAW_BoxesHyp.lean`, `Proofs/ConjAW_StepHyp.lean`, `Proofs/ConjAW_GProof.lean`, `Proofs/ConjAW_LocalBase.lean`, `Proofs/ConjAW_Local.lean`: the box bounds pinning the columns of each segment (`Rlo`/`Rhi`), the forward/backward/K-box hypotheses (`FwdRHyp_of_box`, `BwdCHyp_of_box`, `KHyp_of_box`), the step transition hypotheses (`StepHyp_of_box`, `StepExHyp_of_box`), the classification of segment fillings (`G_classify_S`, existence and uniqueness for short and long segments), and the local masks and their enumeration.
- `Proofs/ConjAW_ReturnBase.lean`, `Proofs/ConjAW_ReturnF.lean`, `Proofs/ConjAW_ReturnT.lean`, `Proofs/ConjAW_Return.lean`: flat colourings, ports and end vectors, and the return table over the unshifted segments (short segments in `ConjAW_ReturnF`, long segments in `ConjAW_ReturnT`, assembled in `ConjAW_Return`).
- `Proofs/ConjAW_Flood.lean`, `Proofs/ConjAW_Masks.lean`, `Proofs/ConjAW_Codec.lean`, `Proofs/ConjAW_Color.lean`, `Proofs/ConjAW_Ghost.lean`: the flood-fill machinery on the frozen specification, readings and runs of an edge set along the templates, encoding and decoding between 2-factors and words (`decode_wordW`, `decodeW`), patched colourings (`colorW`), and no ghost in a tour (`noGhostW`).
- `Proofs/ConjAW_PairRule.lean`, `Proofs/ConjAW_PairMirror.lean`, `Proofs/ConjAW_PairLeft.lean`, `Proofs/ConjAW_PairLeftWalk.lean`, `Proofs/ConjAW_PairLeftCol.lean`, `Proofs/ConjAW_Pairings.lean`, `Proofs/ConjAW_RoutesBase.lean`, `Proofs/ConjAW_Routes.lean`: the pairings engine. `PairRule` derives the closed-form letter masks and edge predicates (`masksW_get_S`, `masksW_get_B`, `arcW_S_iff`, `arcW_B_iff`); `PairMirror` proves the S- and B-letter mirror isomorphisms; `PairLeft`, `PairLeftWalk` and `PairLeftCol` prove the unified left-half walk and flat-colouring inductions; `Pairings` assembles `letter_touch`, `letter_walks` and `letter_color`; `RoutesBase` and `Routes` state the walk relation and prove `routeExistsW`.
- `Proofs/ConjAW_LemmaP.lean`, `Proofs/ConjAW_BLetter.lean`, `Proofs/ConjAW_CountWork.lean`, `Proofs/ConjAW_Count.lean`: the prefix-count bounds behind the box pinning, the long-segment letter assembled from two short halves, and the counting of legal words into chains (`chains_card`, `chains_ncard`).
- `Proofs/ConjAW_Extend.lean`, `Proofs/ConjAW_Join.lean`, `Proofs/ConjAW_Glue.lean`, `Proofs/ConjAW_GlueExt.lean`, `Proofs/ConjAW_Bijection.lean`, `Proofs/ConjAW_Main.lean`: port extension to a segment (`paintW_ok`, `extendW`), connectivity iff legality (`joinW`), the pure graph-theoretic glue layer (near-perfect matchings and `Good` interface graphs in `ConjAW_Glue`, tour-to-word equivalence `bijW` in `ConjAW_GlueExt`), and finally the bijection between tours and legal words (`tour_words`) and the count (`tour_count_general`).

**How the proof works.** The argument follows the alpha = 3, 4, 5 proofs with every numerical constant replaced by a closed form in `A`: from a column `x` in `[0, d)` the next column in `[0, d)` is `x + r mod d`, reached after a short step (S) or a long step (B). The cut is shifted and has `2*floor(A/2) + 1` layers; the return totals add to 6 along the residue cycle, so in a tour they are 3 everywhere and every cut state is all ones. The filling of each segment is then a letter (an S-letter is a bit string in `strings (2*A-1) (A-1)`; the B-letter is the unique `boundary A`), consecutive letters are compatible when their pairings join through the flood fill, and the chains `x, x + r, x + 2r, ...` carry `gA(A, h)` legal strings. No `sorry`, no `admit`, no custom `axiom` and no `native_decide` are used. Several proof modules use local or module-level `set_option maxHeartbeats` (800000 to 4000000) in `ConjAW_Spec`, `ConjAW_StepHyp`, `ConjAW_BoxesHyp`, `ConjAW_ReturnF`, `ConjAW_PairRule`, `ConjAW_PairMirror`, `ConjAW_PairLeftWalk` and `ConjAW_PairLeftCol`; `ConjAW_Spec` also uses `maxRecDepth 8000` with `decide +kernel` for the four standalone sanity tables `table2` to `table5`, which are not needed by `tour_count_general`.

## J. Comb. 1(2): Butler-Graham Conjecture 1 on shuffling weight functions

S. Butler, R. Graham, [J. Comb. 1(2) (2010), 121–139](https://doi.org/10.4310/joc.2010.v1.n2.a3) (arXiv:1003.4422). Section 2.1 of the paper gives an algorithm that produces a shuffling weight function φ on the subscripts 0, …, N−1 (N = kn), and Conjecture 1 (arXiv p. 6; journal p. 128) reads: "The shuffling weight function produced by the algorithm is symmetric.", where symmetric means that φ(i) + φ(N−1−i) is independent of i. The algorithm builds a directed graph on {0, …, n−1} from the lowest uncrossed cell of each column j, assigns the current weight to every cell lying on a directed cycle, crosses those cells out, and repeats with the weight increased by 1.

**The counterexample.** For (k, n) = (6, 32), N = 192, the algorithm produces φ with φ(0) + φ(191) = 0 + 14 = 14, whereas φ(38) + φ(153) = 3 + 10 = 13. The four indices {38, 76, 115, 153} violate symmetry; at the other 188 indices the sum is 14. The output satisfies Definition 1 of the paper, so it is a valid output of the algorithm, not an illegal output.

```lean
def BGShuffle.symmetric (k n : Nat) : Prop :=
  ∀ i : Fin (k * n), (BGShuffle.phi k n)[i.val]! + (BGShuffle.phi k n)[k * n - 1 - i.val]! =
    (BGShuffle.phi k n)[0]! + (BGShuffle.phi k n)[k * n - 1]!
theorem BGShuffle.not_symmetric_6_32 : ¬ BGShuffle.symmetric 6 32
```

`Proofs/BGShuffle.lean` has no imports at all; it uses only the core library, not Mathlib. The definitions `phi` and `symmetric` implement the Section 2.1 algorithm and the paper's notion of symmetry.

**How the proof works.** The theorem specializes the assumed symmetry to i = 38 and i = 0 and closes the goal by `decide +kernel`: the kernel evaluates both sides on the 192-entry list produced by the algorithm and reduces the false equality φ(38) + φ(153) = φ(0) + φ(191), that is 13 = 14. No elaborator evaluation and no compiled code are involved, and no extra axioms are introduced: `BGShuffle.not_symmetric_6_32` depends only on `propext`.

## Australas. J. Combin. 84(2): layered 1423-optimal reverse double lists

J. Krull, L. Pudwell, E. Redmon, A. Reimer-Berg, *Packing patterns in symmetric words*, Australas. J. Combin. 84(2) (2022), 238–257. For a permutation π, ππ^r is the word π followed by its reverse, and a permutation is layered if it avoids 231 and 312 (equivalently, it is a direct sum of decreasing blocks). On p. 250 the authors write: "We conjecture that for all n there exists a layered π such that ππ^r is 1423-optimal", that is, some layered π maximizes the number of occurrences of 1423 in ππ^r over all permutations of size n.

**The counterexample.** For n = 10, p = (1, 8, 7, 6, 5, 4, 3, 9, 2, 10) gives 296 occurrences of 1423 in pp^r, while each of the 512 layered permutations q of size 10 gives at most 294 occurrences in qq^r.

```lean
def rdl (p : List ℕ) : List ℕ := p ++ p.reverse
def occ1423 (w : List ℕ) : ℕ :=
  ((List.range w.length).sublistsLen 4).countP fun q =>
    decide (w.getD (q.getD 0 0) 0 < w.getD (q.getD 2 0) 0 ∧
            w.getD (q.getD 2 0) 0 < w.getD (q.getD 3 0) 0 ∧
            w.getD (q.getD 3 0) 0 < w.getD (q.getD 1 0) 0)
def Contains (p σ : List ℕ) : Prop :=
  ∃ q ∈ (List.range p.length).sublistsLen σ.length,
    ∀ s < σ.length, ∀ t < σ.length,
      (σ.getD s 0 < σ.getD t 0 ↔ p.getD (q.getD s 0) 0 < p.getD (q.getD t 0) 0)
def Layered (p : List ℕ) : Prop := ¬ Contains p [2, 3, 1] ∧ ¬ Contains p [3, 1, 2]

theorem not_layered_optimal_ten :
    ∃ p : List ℕ, p.Perm (List.range' 1 10) ∧
      ∀ q : List ℕ, q.Perm (List.range' 1 10) → Layered q → occ1423 (rdl q) < occ1423 (rdl p)
```

All in namespace `KrullPudwell`. Files (615 lines, Mathlib only):

- `Proofs/KrullPudwell_Defs.lean`: the definitions above, `occ1423_eq` (occurrences as an explicit list of index quadruples), `contains231_iff` and `contains312_iff` (triple forms of the two patterns), and `layeredWords n`, the concatenations of decreasing blocks, with `(layeredWords 10).length = 512`.
- `Proofs/KrullPudwell_Layered.lean`: `layered_mem_layeredFrom` and `layered_mem_layeredWords`: every layered permutation of `[1, 10]` is in `layeredWords 10`.
- `Proofs/KrullPudwell_Count.lean`: `occFast`, a recursive count proved equal to `occ1423` for every word (`occ1423_fast`), `witness_count` (296) and `layered_count` (at most 294 for all 512 words).
- `Proofs/KrullPudwell_Main.lean`: `not_layered_optimal_ten`.

**How the proof works.** If a permutation of an interval with minimum s avoids 231 and 312 and starts with k, every value below k comes before every value above k (otherwise k, y, x is a 231) and the values below k come in decreasing order (otherwise k, x₁, x₂ is a 312); so it starts with the block k, k−1, …, s and the rest is layered on the upper interval. Induction places every layered permutation of size 10 in `layeredWords 10`. The count `occFast` walks the suffixes of the word instead of listing index quadruples; after `occ1423_fast`, `decide +kernel` evaluates it on p_B p_B^r and, in one `List.all` test, on all 512 layered words. `KrullPudwell_Count` sets `maxHeartbeats 8000000` and `maxRecDepth 4096`, and `KrullPudwell_Defs` uses one local `maxHeartbeats 2000000`. No `native_decide` is used.

### Universal disproof for every n ≥ 10

The conjecture fails for every `n ≥ 10`: for each such `n`, no layered permutation `q` of `[1, ..., n]` maximizes `occ1423 (rdl q)`.

```lean
theorem KrullPudwell.not_layered_optimal_all (n : ℕ) (hn : 10 ≤ n) :
    ∃ p : List ℕ, p.Perm (List.range' 1 n) ∧
      ∀ q : List ℕ, q.Perm (List.range' 1 n) → Layered q →
        occ1423 (rdl q) < occ1423 (rdl p)

theorem KrullPudwell.exists_better_of_layered (n : ℕ) (hn : 10 ≤ n) (q : List ℕ)
    (hp : q.Perm (List.range' 1 n)) (hl : Layered q) :
    ∃ p : List ℕ, p.Perm (List.range' 1 n) ∧ occ1423 (rdl q) < occ1423 (rdl p)
```

Files (1,695 lines across 6 new modules, reusing `KrullPudwell_Defs` and `KrullPudwell_Layered` unchanged, with no `set_option` overrides and no `native_decide`):

- `Proofs/KrullPudwell_UnivComp.lean`: `compPerm` (direct sum of decreasing blocks from a composition), `comp_of_mem`, and `bestComposition` (extracting a composition attaining the maximum over `layeredWords n`).
- `Proofs/KrullPudwell_UnivCount.lean`: recursive pattern counters `c1423`, `c312`, `c12`, `c12W`, the equivalence `occ1423_eq_c1423`, general sandwich decompositions (`c312_sandwich`, `c1423_sandwich`) for `P ++ W ++ Q` with `P, Q < W`, adjacent-swap identities (`c12_swap`, `c12Gt_swap`, `c312_swap`, `c1423_swap`), and single-block evaluations on `List.range' s b`.
- `Proofs/KrullPudwell_UnivScore.lean`: exact block-score formula `occ1423_rdl_compPerm` showing `occ1423 (rdl (compPerm s c)) = 2 * halfScore c` where each block of length `b` with `l` smaller and `r = n - l - b` larger letters contributes `2 * (l * r * C(b, 2) + (l + r) * C(b, 3))`, plus reversal symmetry `halfScore_reverse`.
- `Proofs/KrullPudwell_UnivSwap.lean`: `swap_boundary_gain` showing that swapping the adjacent boundary entries between consecutive blocks `a` and `b` in `c₁ ++ [a, b] ++ c₂` (with `l = c₁.sum`, `r = c₂.sum`) changes `occ1423 (rdl ·)` by `2 * l * (b - 1 + r) - (b - 1) * (b - 2)`.
- `Proofs/KrullPudwell_UnivMain.lean`: six-case analysis on `c` with `c.sum ≥ 10` (`exists_better_of_comp`) and the two exported theorems `not_layered_optimal_all` and `exists_better_of_layered`.
- `Proofs/Check/KrullPudwell_Univ.lean`: `#print axioms` check for both theorems.

**How the universal proof works.** By `bestComposition`, it suffices to strictly beat `compPerm 1 c` for every composition `c` of `n ≥ 10`. Peeling off the smallest block gives a sandwich `P ++ W ++ P^r` with `P < W`, yielding both the closed block score `2 * halfScore c` (and hence reversal invariance `halfScore c.reverse = halfScore c`) and the exact adjacent-boundary swap formula via two single-swap steps on the two-block core. Any composition of `n ≥ 10` then admits either a strictly better composition (splitting a trailing block `b ≥ 4` into `[b - 1, 1]`, replacing `[1, m, 1]` by `[1, m - 1, 2]` for `m ≥ 8`, replacing `[1, a, b, 1]` by `[2, a - 1, b, 1]` for `a ≥ 14`, or by `[1, 2, a + b - 4, 2, 1]` for the 45 finite cases `5 ≤ b ≤ a ≤ 13` checked by `decide`) or a strictly improving adjacent-boundary swap (after reversing `c` if needed).

## Generalized Thue–Morse monochromatic arithmetic progressions (JCTA 203 (2024), 105831)

I. Aedo, U. Grimm, N. Mañibo, Y. Nagai and P. Staynova ([Monochromatic arithmetic progressions in automatic sequences with group structure](https://doi.org/10.1016/j.jcta.2023.105831), J. Combin. Theory Ser. A **203** (2024), 105831; arXiv:2302.12908, Section 3.4.1, Proposition 30) showed that for any fixed point of the length-`L` cyclic generalized Thue–Morse substitution `u ↦ (u + 0)(u + 1)⋯(u + L - 1) (mod L)`, the maximum length `A(L^n - 1)` of a monochromatic arithmetic progression of difference `L^n - 1` satisfies `A(L^n - 1) ≥ L^n + 2L` if `L ∣ n` and `A(L^n - 1) ≥ L^n` otherwise, and conjectured that these lower bounds are exact for all `L ≥ 2` and `n ≥ 1`. (Parshina settled the prime-alphabet case `L = q` in 2017/2018; composite alphabets `L` remained open.)

```lean
def GTMAP.maxAPLen (L n : ℕ) : ℕ :=
  if L ∣ n then L ^ n + 2 * L else L ^ n

theorem GTMAP.gtm_ap_exact (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w) :
    (∃ c : ℕ, MonoAP w c (L ^ n - 1) (maxAPLen L n)) ∧
    (∀ c k : ℕ, MonoAP w c (L ^ n - 1) k → k ≤ maxAPLen L n)

theorem GTMAP.gtm_overlap_free (L a : ℕ) (hL : 2 ≤ L)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w)
    (x₀ u : ℕ) (hu : 1 ≤ u) :
    ¬ ∀ t : ℕ, t ≤ u → w (x₀ + t + u) = w (x₀ + t)

theorem GTMAP.gtm_ap_upper_lt (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w)
    (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < L ^ n - 1)
    (c k : ℕ) (h : MonoAP w c d k) :
    k ≤ L ^ n

theorem GTMAP.gtm_ap_max_all_diff (L n a : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (w : ℕ → ℕ) (hw : IsGTMFixedPoint L a w) :
    (∃ c : ℕ, MonoAP w c (L ^ n - 1) (maxAPLen L n)) ∧
    (∀ d : ℕ, 1 ≤ d → d < L ^ n → ∀ c k : ℕ, MonoAP w c d k → k ≤ maxAPLen L n)
```

Files (`361` lines in `GTMAP.lean`, `7` lines in `Check/GTMAP.lean`, `733` lines in `GTMAPAll.lean`, `12` lines in `Check/GTMAPAll.lean`, zero `set_option` overrides, zero `native_decide`):

- `Proofs/GTMAP.lean`: base-`L` digit-sum `digitSum`, canonical fixed point `gtmFixed`, fixed-point predicate `IsGTMFixedPoint` and uniqueness (`gtmFixed_isFixedPoint`, `isGTMFixedPoint_eq`), lower-bound attainment (`gtm_ap_lower`), universal upper bound (`gtm_ap_upper`), and combined exactness theorem (`gtm_ap_exact`).
- `Proofs/Check/GTMAP.lean`: `#print axioms` check for all five exported theorems in `GTMAP.lean`.
- `Proofs/GTMAPAll.lean`: overlap-freeness (`gtm_overlap_free`), universal upper bound `k ≤ L^n` for all smaller differences `1 ≤ d < L^n - 1` (`gtm_ap_upper_lt`), and full composite-alphabet generalization of Parshina's Theorem 1 (`gtm_ap_max_all_diff`).
- `Proofs/Check/GTMAPAll.lean`: `#print axioms` check for `gtm_overlap_free`, `gtm_ap_upper_lt`, and `gtm_ap_max_all_diff`.

**How the proof works.** Every fixed point starting at `a % L` equals `i ↦ (a + digitSum L i) % L`. For `d = Q - 1` (`Q = L^n`), stepping by `d` decrements the residue modulo `Q` by `1` while incrementing the quotient by `1`, except at a zero-crossing `x = b * Q` where `digitSum L (b * Q + (Q - 1)) = digitSum L b + n * (L - 1) ≡ digitSum L b - n (mod L)`. Thus when `¬(L ∣ n)` no zero-crossing preserves color, giving `k ≤ Q`, attained at `c = Q - 1`. When `L ∣ n` (so `n ≥ L ≥ 2` and `Q > L`), any zero-crossing `c + j * d = b * Q` with `j ≥ L` and `j + L + 1 < k` forces a single-carry step at `j - L` (`(b - L) % L = L - 1`) and at `j + L` (`(b + L - 1) % L = L - 1`), which contradict modulo `L`. Applying this barrier to `j₀ = c % Q` (if `j₀ ≥ L`) or to `j₀ + Q` (if `j₀ < L`) immediately yields `k ≤ Q + 2L`. The lower bound is attained uniformly at `c = (L^L - 1) * Q^2 - (L - 1) * (Q - 1)`. For `1 ≤ d < Q - 1`, if `g = gcd(d, Q) > 1` then pairing indices at stride `M = Q / g` shifts base-`Q` quotients by `u = d / g` across an interval of length at least `u`, contradicting `gtm_overlap_free` (proved by stripping factors of `L` from `u` and noting that consecutive increments cannot both trigger a carry). If `gcd(d, Q) = 1`, the progression hits every residue modulo `Q` before index `Q`, and a one-step digit-sum mismatch (when `¬(L ∣ s_L(d))`, or when `d` has a non-maximal digit above a maximal digit `L - 1`, or when its bottom two digits are both `< L - 1`) or a two-step carry mismatch on `{L + (L - 1), 2L + (L - 1)}` (when `d = Q - r` with `2 ≤ r ≤ L - 1`) forces `k ≤ Q`.

## Sobolewski's Conjecture 3 on monochromatic arithmetic progressions in the Thue–Morse word (TCS 1018 (2024), 114815)

B. Sobolewski ([On monochromatic arithmetic progressions in binary words associated with pattern sequences](https://doi.org/10.1016/j.tcs.2024.114815), Theoretical Computer Science **1018** (2024), 114815; arXiv:2204.05287v2, Section 6, Conjecture 3) conjectured that for every positive integer `d ≥ 1`, the maximum length `A_t(d)` of a monochromatic arithmetic progression of difference `d` in the binary Thue–Morse word `t(n) = s_2(n) mod 2` satisfies `A_t(d) ≤ d + 5`, with equality if and only if `d = 2^k - 1` for some even `k ≥ 2`.

```lean
def SobolewskiConj3.thueMorse (i : ℕ) : ℕ := GTMAP.digitSum 2 i % 2

theorem SobolewskiConj3.thueMorse_ap_le_add_five (a : ℕ) (w : ℕ → ℕ)
    (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d) (c k : ℕ) (h : GTMAP.MonoAP w c d k) :
    k ≤ d + 5

theorem SobolewskiConj3.thueMorse_ap_le_add_four_of_not_even_mersenne (a : ℕ) (w : ℕ → ℕ)
    (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d)
    (hne : ¬ ∃ m : ℕ, 1 ≤ m ∧ d = 2 ^ (2 * m) - 1)
    (c k : ℕ) (h : GTMAP.MonoAP w c d k) :
    k ≤ d + 4

theorem SobolewskiConj3.sobolewski_conjecture_3 (a : ℕ) (w : ℕ → ℕ)
    (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ c k : ℕ, GTMAP.MonoAP w c d k → k ≤ d + 5) ∧
    ((∃ c : ℕ, GTMAP.MonoAP w c d (d + 5)) ↔ ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ d = 2 ^ k - 1)
```

Files (`769` lines across 7 modules, zero `set_option` overrides, zero `native_decide`):

- `Proofs/SobolewskiConj3_Base.lean` (94 lines): binary digit-sum identities (`bit`, `blk`, `complement`, `oddPair`), surjectivity modulo `2^k` for odd `d` (`hit`), and the three-term carry obstruction (`triple`).
- `Proofs/SobolewskiConj3_Pack.lean` (91 lines): tail packing bound (`pack`) showing that any set `F` of forbidden residues `r < q` with `s_2(r) + s_2(q - 1 - r) ≢ k (mod 2)` forces `|F| ≤ ⌈(q - 4) / t⌉` whenever `t * q ≤ 2^k` and `L ≥ d + 5`, plus a direct `triple` refutation when `q = 5`.
- `Proofs/SobolewskiConj3_Core.lean` (136 lines): reduction from even to odd `d` (`core`), handling of `d = 1` and `d = 2^(k+1) - 1` (via `GTMAP.gtm_ap_exact`), and split of all remaining odd `d` into the near-power-of-two case `d = 2^k + a` (`3a < 2^k`) and the sub-power-of-two case `d = 2^k - q` (`3q ≤ 2^k`).
- `Proofs/SobolewskiConj3_Sum.lean` (212 lines): exact 2-adic recurrences and sharp bounds for the Thue–Morse convolution sum `D(m) = ∑_{r=0}^m (-1)^{s_2(r) + s_2(m-r)}`, proving `-(m+5) ≤ 3 D(m) ≤ m+3` for even `m ≥ 2` with equality classification (`sharp`), yielding `forbidden_bound`.
- `Proofs/SobolewskiConj3_Wit.lean` (165 lines): explicit three-term same-parity witness `r < a` with `s_2(r) ≡ s_2(r+a) ≡ s_2(r+2a) (mod 2)` for every odd `a ≥ 3`, `a ≠ 11` (`witness`), with `a = 11` handled by `r = 12` in `_Core`.
- `Proofs/SobolewskiConj3.lean` (62 lines): combines `_Core`, `_Sum`, `_Wit`, and `GTMAP.gtm_ap_exact` into the three public theorems.
- `Proofs/Check/SobolewskiConj3.lean` (9 lines): `#print axioms` check for all three exported theorems.

**How the proof works.** Even differences halve (`d ↦ d/2`, `c ↦ ⌊c/2⌋`), immediately giving `k ≤ d/2 + 5 ≤ d + 4` by strong induction. For odd `d`: `d = 1` gives `k ≤ 2`, and `d = 2^{k+1} - 1` is settled by `GTMAP.gtm_ap_exact` (`k + 1` even gives `d + 5`, attained; `k + 1` odd gives `d + 1`). Every remaining odd `d` lies either in `(2^k, (4/3) 2^k)` (`d = 2^k + a`, `a` odd, `3a < 2^k`) or in `[(2/3) 2^k, 2^k - 3]` (`d = 2^k - q`, `q ≥ 3` odd, `3q ≤ 2^k`). In the upper range, `a = 1` gives a direct 5-step carry parity contradiction (`plusOne`), while every odd `a ≥ 3` admits a residue `r` with `r + 2a < 2^k` and `s_2(r) ≡ s_2(r+a) ≡ s_2(r+2a) (mod 2)` (`witness`, plus `r = 12` for `a = 11`), which hits at some `j < 2^k ≤ d - 1` and forces `y, y+1` both odd via `triple`. In the lower range, every residue `r < q` with `s_2(r) + s_2(q-1-r) ≢ k (mod 2)` cannot occur before index `d + 4` (else `c + jd` and `c + (j+1)d` share the same quotient modulo `2^k` with incompatible digit-sum parity), and consecutive occurrences in `[d+4, 2^k)` are spaced by at least `t = ⌊2^k / q⌋ ≥ 3`, forcing `|F| ≤ ⌈(q-4)/t⌉`. Meanwhile, the convolution sum `D(q-1) = ∑_{r=0}^{q-1} (-1)^{s_2(r)+s_2(q-1-r)}` obeys `-(q+4) ≤ 3 D(q-1) ≤ q+2`, with equality on the lower bound only when `q - 1 = 4^r` or `q - 1 = 2·4^r - 4` (where `k` odd forces `4q ≤ 2^k`, bumping `t ≥ 4`), contradicting the packing bound in every case.

## FindStat Statistic 494: disproof of Conjecture 6.39 at n = 30 (Math. Comp. 96 (2027), 471–508)

A. Adams, J. Elder, N. Lafrenière, E. McNicholas, J. Striker and A. Welch ([Cyclic sieving on permutations: An analysis of maps and statistics in the FindStat database](https://doi.org/10.1090/mcom/4166), *Mathematics of Computation* **96**(363) (2027), 471–508, published online 12 December 2025; arXiv:2402.16251v2, Section 6.3, Conjecture 6.39; v1: Conjecture 5.38) proved that for every odd `n ≥ 3`, the number `invLe3 σ` of inversions of distance at most 3 in a permutation `σ ∈ S_n` (FindStat `St000494`) exhibits the cyclic sieving phenomenon under involutions without fixed points, and conjectured that the same holds for all even `n ≥ 2` (verified in their paper for `n ≤ 10`). For a fixed-point-free involution on `S_n`, the cyclic sieving condition at `q = -1` requires `altSum n = ∑_{σ ∈ S_n} (-1)^{invLe3 σ} = 0`. We refute Conjecture 6.39 at `n = 30` by proving `altSum 30 ≡ 10 (mod 31)`, hence `altSum 30 ≠ 0`.

```lean
def FindStat494.invLe3 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1.1 < p.2.1 ∧ p.2.1 ≤ p.1.1 + 3 ∧ σ p.2 < σ p.1).card

def FindStat494.altSum (n : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (-1 : ℤ) ^ invLe3 σ

def FindStat494.compPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ.trans Fin.revPerm

theorem FindStat494.altSum_30_mod_31 : ((altSum 30 : ℤ) : ZMod 31) = 10
theorem FindStat494.altSum_30_ne_zero : altSum 30 ≠ 0
theorem FindStat494.refute_csp_30 (g : Equiv.Perm (Fin 30) → Equiv.Perm (Fin 30))
    (hfp : ∀ σ, g σ ≠ σ) :
    altSum 30 ≠ ((Finset.univ.filter fun σ => g σ = σ).card : ℤ)
theorem FindStat494.not_csp_complement_30 :
    altSum 30 ≠ ((Finset.univ.filter fun σ : Equiv.Perm (Fin 30) => compPerm σ = σ).card : ℤ)
theorem FindStat494.not_conjecture_6_39 :
    ¬ (∀ n : ℕ, 2 ≤ n → Even n → altSum n = 0)
```

Files (`5,203` lines across 10 modules, zero `set_option` overrides, zero `native_decide`):

- `Proofs/FindStat494_Defs.lean` (50 lines): `invLe3`, `altSum`, `compPerm`, `compPerm_involutive`, and `compPerm_no_fixed_point`.
- `Proofs/FindStat494_Telescope.lean` (456 lines): reciprocal table `invTab` in `ZMod 31`, simplex weight `simplexValFrom`/`simplexVal`, `simplexVal_replicate_mul_factorial`, partial-fraction potential `phiVal`, and the full slot-insertion telescoping identity `telescope_sum`.
- `Proofs/FindStat494_Peel.lean` (923 lines): 8-pattern two-sided weighted permutation sum `weightedSum2`, `weightedSum2_zero_mul_factorial`, one-step vertex-0 peeling identity `peel_step2`, and vertex-reversal symmetry on `Fin 18` (`rev_weightedSum2_18`).
- `Proofs/FindStat494_State.lean` (533 lines): merge-sort canonicalized symbolic state transition `stepState`, `peel_iter`, and the exact double-peel reduction `double_peel_30` from `Fin 30` to `Fin 6` (12 peels `30 → 18`, reversal at `18`, 12 peels `18 → 6`).
- `Proofs/FindStat494_Glue.lean` (786 lines): `Fin 6` gluing bijection `Equiv.Perm (Fin 6) ≃ Fin 20 × Fin 6 × Fin 6`, exact sign factorization (`revSign18_mul_signP2_fin6`), collapse of `stateAfter 12` to 6 sparse 3-variable polynomials (`collapsePoly`), complementary-interleaving pairing cutting 20 interleavings to 10 (`glue_fin6_ten`), and rank-1 factorization soundness (`interSum_eq_groups`).
- `Proofs/FindStat494_Eval.lean` (646 lines): pure-`ℕ` mirror of state transitions, polynomial collapse, linear combinations, and cut-at-3 bucketed contractions (`pairEval0N`, `pairEval2N`) with soundness proofs to `ZMod 31`.
- `Proofs/FindStat494_EvalData.lean` (1,419 lines): kernel-verified (`decide +kernel`) checkpoints for `stateAfter 12`, the 6 collapsed polynomials `P0..P5`, and the 30 linear combinations `Q_V0..Q_V29`.
- `Proofs/FindStat494_EvalInter.lean` (302 lines): kernel-verified evaluations of all 10 interleaving sums (`interSum_0_eq` through `interSum_9_eq`) and `weightedSum2_30_eq_21`.
- `Proofs/FindStat494.lean` (50 lines): combines `weightedSum2_zero_mul_factorial`, `weightedSum2_30_eq_21`, and `30! ≡ 30 (mod 31)` to prove `altSum_30_mod_31` and all refutation theorems.
- `Proofs/Check/FindStat494.lean` (38 lines): exact type pins and `#print axioms` checks for all seven exported theorems.

**How the proof works.** For any exponent vector `e : Fin M → ℕ` with `∑ e + M ≤ 30`, the simplex weight `simplexVal (ofFn (e ∘ τ))` is the product `∏_k (∑_{r ≤ k} (e (τ r) + 1))^{-1}` in `ZMod 31` (matching the volume of a weighted order polytope, purely algebraically without measure theory). At `e = 0`, `simplexVal` equals `(M!)^{-1}` in `ZMod 31`, so `weightedSum2 0 allPat allPat * M! = altSum M (mod 31)`. Decomposing `τ ∈ S_{N+7}` by the rank `k0` of vertex `0` makes the three edges `(0,1), (0,2), (0,3)` contribute a threshold sign depending only on the ranks of `1, 2, 3`, and the partial-fraction telescoping identity `telescope_sum` eliminates vertex `0` in one step into a linear combination of `weightedSum2` on `Fin (N+6)` over the 8 possible front-triangle edge patterns `Pat = Bool × Bool × Bool`, leaving all vertices `≥ 3` untouched. Twelve peels reduce `Fin 30` to `Fin 18`; reversing the 18 vertices moves the front exponents and pattern to the tail (`rev_weightedSum2_18`, using `|E(G_3(18))| = 48`), and twelve more peels reduce `Fin 18` to `Fin 6` with the same 12-step state `stateAfter 12` acting symmetrically on both ends. Gluing on `Fin 6` via `Fin 20 × S_3 × S_3` collapses `stateAfter 12` to 6 sparse 3-variable polynomials, pairs complementary interleavings (`glue_fin6_ten`, factor `-2`), and evaluates the 10 remaining interleavings via rank-1 factorizations and cut-at-3 bucketed contractions in pure `ℕ` arithmetic checked by `decide +kernel`, giving `weightedSum2 30 = 21` and `altSum 30 ≡ 21 · 30 ≡ 10 (mod 31)`.

## Homomesic permutation patterns under Lehmer code rotation: Problem 4.36, in part (Math. Comp. 93 (2024), 921–976)

J. Elder, N. Lafrenière, E. McNicholas, J. Striker and A. Welch ([Homomesies on permutations: An analysis of maps and statistics in the FindStat database](https://doi.org/10.1090/mcom/3866), *Mathematics of Computation* **93**(346) (2024), 921–976; arXiv:2206.13409) asked in Problem 4.36 which permutation patterns are homomesic under Lehmer code rotation. They proved that all six `ab-c` patterns and three pair sums of classical length-3 patterns are homomesic (Propositions 4.30 and 4.31), and stated without proof that single classical patterns of length at least 3 are not (Remark 4.32). We prove linear classifications in length 3, the failure of every single classical or consecutive pattern in length 4 for all `n ≥ 4`, and several results on patterns anchored at the ends of the permutation. The next section treats all length-4 vincular patterns and longer patterns.

```lean
theorem LehmerHomomesy.classical3_linear_homomesic_iff {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) ↔
    (α 0 - α 1 = α 2 - α 3 ∧ α 2 - α 3 = α 4 - α 5)
theorem LehmerHomomesy.vincA_BC_linear_homomesic_iff {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occVincA_BC (pat3 i) σ : ℤ)) ↔
    (α 0 = α 2 ∧ α 3 = α 5 ∧ α 1 + α 4 = α 0 + α 5)
theorem LehmerHomomesy.consec3_linear_homomesic_iff {n : ℕ} (hn : 4 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occConsecutive (pat3 i) σ : ℤ)) ↔
    α 1 + α 4 = α 2 + α 3
theorem LehmerHomomesy.classical4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n)
    (pat : Equiv.Perm (Fin 4)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ))
theorem LehmerHomomesy.consecutive4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n)
    (pat : Equiv.Perm (Fin 4)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occConsecutive pat σ : ℤ))
theorem LehmerHomomesy.not_homomesic_single_at_len {k : ℕ} (hk : 4 ≤ k)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin k) => (occGen pat adj σ : ℤ))
```

The pattern order in `pat3` is 123, 132, 213, 231, 312, 321. The library also proves `classical2_homomesic`, `vincAB_C_homomesic`, `classical3_fourth_invariant`, and the anchored results `startPair_homomesic`, `endBlock_homomesic`, `startBlock_odd_homomesic`, `startBlock_even_iff`, `startClassical_not_homomesic`, `startConsec23_not_homomesic`, `lastEntry_not_homomesic`, `firstLtLast_not_homomesic`.

Files (`8,168` lines across 12 modules, zero `set_option` overrides, zero `native_decide`): `Proofs/LehmerHomomesy_{WitnessData,Defs,Orbit,Projection,Bridge,Consecutive3,Classical3,Vincular3,Obstruction4,Barred}.lean`, `Proofs/LehmerHomomesy.lean`, and `Proofs/Check/LehmerHomomesy.lean`, which restates the 23 main statements and prints their axioms.

**How the proof works.** Over an orbit, single Lehmer digits and adjacent digit pairs are uniform, which gives the positive results. For the negative results, let `ins(x, τ)` put an entry of rank `x` in front of `τ`. For classical and `a-bc` patterns of length 3, `∑ₓ occ(ins(x, τ)) = (n+2) occ(τ) + g(τ)` with `g` homomesic, so a difference between two orbits of `S_6` survives, multiplied by a nonzero product, in every `S_n` with `n ≥ 6`. In length 4 the same insertion mixes a pattern with the three patterns obtained by moving its first entry. The resulting recurrence has the solution `1440 Δ_n(q) = n! P_q(n)` with `P_q` an integer quadratic that is `4 mod 8` at every integer, so `Δ_n(q) ≠ 0`.

## Single patterns of length at least 4 under Lehmer code rotation: Problem 4.36, continued (Math. Comp. 93 (2024), 921–976)

This continues the previous section. An adjacency mask `adj` says which consecutive letters of the pattern must be adjacent in the permutation; the all-`false` mask gives classical patterns and the all-`true` mask gives consecutive patterns. We prove that no single vincular pattern of length 4 is homomesic for any `n ≥ 4`, that a pattern of length `k ≥ 4` whose last four letters must be adjacent (in particular a consecutive pattern) is not homomesic for any `n ≥ k`, and that for every mask except `1…101` a pattern of length `k ≥ 4` is homomesic for at most two values of `n`, and for no `n` if `k ≥ 20`.

In fact no single vincular pattern of length `k ≥ 4` is homomesic for any `n ≥ k`, with any mask. This is `vincular_single_not_homomesic` below; it covers the mask `1…101` and the lengths `5 ≤ k ≤ 19` as well.

```lean
theorem LehmerHomomesy.vincular_single_not_homomesic {k n : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))
theorem LehmerHomomesy.vincular4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin 4))
    (adj : Fin (4 - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))
theorem LehmerHomomesy.endBlock4_single_not_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ∀ i : Fin (k - 1), k ≤ i.1 + 4 → adj i = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))
theorem LehmerHomomesy.vincular_single_homomesic_at_most_two {k : ℕ} (hk : 4 ≤ k)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true)) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E →
      ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))
theorem LehmerHomomesy.vincular_single_not_homomesic_of_twenty_le {k n : ℕ} (hk : 20 ≤ k)
    (hn : k ≤ n) (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))
```

`consecutive_single_not_homomesic`, `classical_single_homomesic_at_most_two`, and `classical_single_not_homomesic_of_twenty_le` are the special cases for consecutive and classical patterns.

Files (`33,349` lines across 84 files, zero `native_decide`; the only `set_option` is `Elab.async false`): `Proofs/LehmerChar_{Basic,Avg,Count,General,Coef4,Table4,T1,Integral,RootBound,RootEq,LargeK,MidK,LowK}.lean`, `Proofs/LehmerChar_Except*.lean` (17 files), `Proofs/LehmerChar.lean`, and `Proofs/Check/LehmerChar.lean`, which restates seven of the statements and prints their axioms. The general theorem is in `Proofs/LehmerEdge_All.lean`, checked by `Proofs/Check/LehmerEdgeAll.lean`; it uses `Proofs/LehmerChar_{PhiD,Parity,Bulk,Slope,BulkPoly,Mask101}.lean` and `Proofs/LehmerEdge_*.lean`. The 30 files `LehmerEdge_L05`–`L19` and `LehmerEdge_M05`–`M19` hold the finite checks for each length.

**How the proof works.** Let `L_i` be the Lehmer code digit at position `i`, counted from `0`. The sign `χ = (-1)^(L_(n-2) + L_(n-4))` is constant on every orbit and sums to zero over all permutations, and all orbits have the same size, so the sum of `f(σ) χ(σ)` over all permutations vanishes for every homomesic statistic `f`. Only placements of the pattern that use the last positions contribute to the sum over all permutations, and grouping them by which of the last four positions they use turns the weighted sum into a quadratic polynomial in `n - k` times a positive binomial coefficient. This gives at most two values of `n`. In length 4 the kernel evaluates the coefficient tables and checks the finitely many integer roots by orbit sums for `n = 7, 8, 9`. For `k ≥ 20` there is a second condition: an orbit sum is an integer, so `k!` divides `lcm(1, …, n)` times the number of placements. For large `k` this forces `n` to be much larger than any root of the polynomial. For `20 ≤ k ≤ 39` the kernel checks that no `n - k` satisfies both the root equation and the divisibility; this check does not involve the pattern. The mask `1…101` and the lengths `5 ≤ k ≤ 19` use the signs `(-1)^(L_(n-2) + L_(n-D))` for even `D`. For `1…101` the signs with `D = 4, 6, 8` bound `n - k`. For `5 ≤ k ≤ 19` the signs with `D` close to `n` involve only the first few letters of the pattern, and the kernel runs through the remaining cases. Eight patterns (four of length 5, four of length 7) pass all these conditions and are excluded by direct orbit sums.

## Linear combinations of classical patterns under Lehmer code rotation: Problem 4.36, continued (Math. Comp. 93 (2024), 921–976)

This continues the previous two sections. Give each classical pattern of length `k` a coefficient. If the coefficient is a sum of functions of the single Lehmer digits of the pattern, the combination of the counts is homomesic, for every `k` and `n`. For `k = 3` and `k = 4` with `n ≥ 8` there are no other homomesic combinations. For every `k ≥ 5` and `n ≥ k` there are others, because the number of inversions times the number of occurrences of `213` and `231` is homomesic for every `n`.

```lean
theorem LehmerLin4.homomesic_of_digit_sum {n k : ℕ} (g : Fin k → ℕ → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ pat : Equiv.Perm (Fin k), (∑ j, g j (lehmerCodeOf pat j).1) * (occClassical pat σ : ℤ))
theorem LehmerLin4.classical4_combination_homomesic_iff {n : ℕ} (hn : 8 ≤ n)
    (c : Equiv.Perm (Fin 4) → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ pat : Equiv.Perm (Fin 4), c pat * (occClassical pat σ : ℤ)) ↔
    ∃ g : Fin 4 → ℕ → ℤ, ∀ pat, c pat = ∑ j, g j (lehmerCodeOf pat j).1
theorem LehmerLin4.classical4_set_homomesic_iff {n : ℕ} (hn : 8 ≤ n) (A : Finset (Equiv.Perm (Fin 4))) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => ∑ pat ∈ A, (occClassical pat σ : ℤ)) ↔
    ∃ (j : Fin 4) (V : Finset ℕ), ∀ pat, pat ∈ A ↔ (lehmerCodeOf pat j).1 ∈ V
theorem LehmerProduct.inv_mul_middle_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occClassical (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) σ : ℤ) *
        ((occClassical pat213 σ : ℤ) + occClassical pat231 σ))
theorem LehmerProduct.exists_homomesic_not_digit_sum {n k : ℕ} (hk : 5 ≤ k) (hn : k ≤ n) :
    ∃ c : Equiv.Perm (Fin k) → ℤ,
      IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
        ∑ pat : Equiv.Perm (Fin k), c pat * (occClassical pat σ : ℤ)) ∧
      ¬ ∃ g : Fin k → ℕ → ℤ, ∀ pat, c pat = ∑ j, g j (lehmerCodeOf pat j).1
```

`classical3_combination_homomesic_iff` is the statement for `k = 3`. Files (`2,050` lines, no `native_decide`): `Proofs/LehmerDigitPattern.lean`, `Proofs/LehmerLin4{_Eval,_Base,_Data,,_Cor}.lean`, `Proofs/LehmerProduct.lean`, `Proofs/LehmerProduct_Fail.lean`, and `Proofs/Check/LehmerLin4.lean`, which prints the axioms. The programs for the dimension of the space of homomesic combinations at small `n`, and for `k = 5`, are in [`scripts/lehmer-combinations`](scripts/lehmer-combinations); that part is not formalized.

**How the proof works.** Summing over the first letter turns a homomesic combination on `S_(n+1)` into one on `S_n` with new coefficients. For `k = 4` this map preserves 17 functionals up to positive factors and triangular terms, so it is enough to show that they vanish at `n = 8`, where the kernel evaluates 18 orbits. For the product, two digits with moduli `m` and `m'` see each other along an orbit only modulo `gcd m m'`. Averaging over residue classes replaces both moduli by the gcd, and the reflection `t ↦ -1 - t` cancels the two mixed terms.

## Homomesic pattern combinations of every length under Lehmer code rotation (Math. Comp. 93 (2024), 921–976, Problem 4.36, continued)

`homSpace k n` is the space of rational combinations of the counts of the `k!` classical patterns of length `k` on `S_n` that have the same average on every orbit of Lehmer code rotation. For every `k` its dimension is at least `∑ r, C(k+1-r, 2r)`, that is `1, 2, 4, 7, 12, 21, 37, 65, …` ([A005251](https://oeis.org/A005251)), for `n ≥ (k+2)^2`.

```lean
theorem LehmerHomomesy.intCast_mem_homSpace {k n : ℕ} (c : Equiv.Perm (Fin k) → ℤ) :
    (fun p => (c p : ℚ)) ∈ homSpace k n ↔
      IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => ∑ pat, c pat * (occClassical pat σ : ℤ))
theorem LehmerHomomesy.le_finrank_homSpace {k n : ℕ} (hn : (k + 2) ^ 2 ≤ n) :
    ∑ r ∈ range (k + 1), (k + 1 - r).choose (2 * r) ≤ Module.finrank ℚ (homSpace k n)
```

Files (`1,663` lines, no `native_decide`): `Proofs/LehmerCob{_Defs,_Fd,_Indep,_Count,_Tuple,_Span,}.lean` and `Proofs/Check/LehmerCob.lean`, which prints the axioms. The paper extends the bound to `n ≥ 2k-1` and shows equality for `3 ≤ k ≤ 7` and `n ≥ 2k`. These two parts are not formalized; the second uses a computation of orbit sums with the programs in [`scripts/lehmer-combinations`](scripts/lehmer-combinations).

**How the proof works.** A polynomial `g` with `g(0) = g(m)` sees a rotated digit modulo `m` as `x + 1`, also at the wrap-around. Let `G` be a sum of products of such polynomials in the digits. Then `G ∘ T - G` averages to `0` on every orbit, and its terms of highest degree cancel, so it is a combination of shorter patterns than `G`. For the independence, take the mixed difference in the digits at the positions of a longest term. What remains is a polynomial that is invariant under the diagonal shift although each variable occurs in each of its leading monomials, and this forces it to be `0`.

## The dimension of the space of homomesic pattern combinations under Lehmer code rotation (Math. Comp. 93 (2024), 921–976, Problem 4.36, continued)

The lower bound of the previous section is the exact dimension: for every `k` and all sufficiently large `n`, the space `homSpace k n` has dimension `∑ r, C(k+1-r, 2r)`. The proof does not give a value for the threshold.

```lean
theorem LehmerLim.finrank_homSpace_eventually (k : ℕ) : ∃ n₀, ∀ n ≥ n₀,
    Module.finrank ℚ (LehmerHomomesy.homSpace k n) =
      ∑ r ∈ range (k + 1), (k + 1 - r).choose (2 * r)
```

Files (`27,059` lines across 49 files, zero `set_option`, zero `native_decide`): `Proofs/LehmerSwap{,Eq}.lean`, `Proofs/LehmerPi{,_Count,_Div}.lean`, `Proofs/LehmerLim_Defs.lean`, `Proofs/LehmerFin_*.lean` (8 files), `Proofs/LehmerDen_*.lean` (33 files), `Proofs/LehmerTop{_Count,}.lean`, and `Proofs/Check/LehmerTop.lean`, which prints the axioms.

**How the proof works.** Let `n → ∞` and fix the relative positions of finitely many digits. The Fourier coefficients of a pattern combination in these digits, suitably scaled, converge to explicit limit functionals (`LehmerFin_*`). If the frequencies satisfy a resonance condition, the character is invariant under the rotation, so the coefficients of homomesic combinations vanish. Hence the dimension is eventually at most that of the space on which all resonant limit functionals vanish. Two opposite frequencies that tend to infinity at neighbouring positions show that every vector of this limit space satisfies a combinatorial swap condition (`LehmerDen_*`). The solutions of the swap condition form a space of dimension `2^(k-1)` with an explicit basis (`LehmerSwap*`), and on this basis the resonances become a divisibility condition for polynomials, which gives the count (`LehmerPi*`, `LehmerTop_Count`).

## Homomesic combinations of patterns that end in an adjacent pair under Lehmer code rotation (Math. Comp. 93 (2024), 921–976, Problem 4.36, continued)

`homSpaceV (lastAdj k) n` is the space of rational combinations of the `k!` vincular patterns of length `k` whose last two letters must be adjacent that have the same average on every orbit of Lehmer code rotation on `S_n`. Its dimension is at least `k` for `n ≥ k ≥ 3`.

```lean
theorem LehmerAdj.le_finrank_homSpaceV {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    k ≤ Module.finrank ℚ (homSpaceV (lastAdj k) n)
```

Files (`810` lines, no `native_decide`): `Proofs/LehmerAdj_{Count,Low}.lean` and `Proofs/Check/LehmerAdj.lean`, which prints the axioms. The paper also reports computed upper bounds that match for `4 ≤ k ≤ 7` and several `n`. They are not formalized; the programs are in [`scripts/lehmer-adjacent`](scripts/lehmer-adjacent).

**How the proof works.** The constant, the comparison of the last two letters, and `k-2` weighted descent numbers of the pattern are independent. The weights are chosen so that in the combination of the counts the comparison of the positions `p < r` has the same coefficient for all `r ≥ p + 2`. The combination is then a sum of single Lehmer digits and comparisons of neighbouring letters, and both are homomesic.

## The dimension for patterns that end in an adjacent pair under Lehmer code rotation (Math. Comp. 93 (2024), 921–976, Problem 4.36, continued)

The lower bound of the previous section is the exact dimension: for every `k ≥ 3` and all sufficiently large `n`, the space `homSpaceV (lastAdj k) n` has dimension `k`. The proof does not give a value for the threshold.

```lean
theorem LehmerLim.finrank_homSpaceV_eventually {k : ℕ} (hk : 3 ≤ k) : ∃ n₀, ∀ n ≥ n₀,
    Module.finrank ℚ (LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n) = k
```

Files (`10,340` lines across 34 files, in addition to the two previous sections; no `native_decide`): `Proofs/LehmerPin_*.lean` (31 files), `Proofs/LehmerPert.lean`, `Proofs/LehmerLast.lean`, and `Proofs/Check/LehmerPin.lean`, which prints the axioms.

**How the proof works.** Characters that balance the two adjacent places separately give limit functionals for `n → ∞` (`LehmerPin_First`, `LehmerPin_Reson`). When the pair and two other characters move to the right end and the frequencies tend to infinity, the functionals give a condition on merged letters (`LehmerPin_Merge`). It shows that a limit of homomesic combinations is a multiple of the comparison of the last two letters, plus a function that ignores the next-to-last letter, plus a function that ignores the last letter (`LehmerPin_Decomp`). Two characters at the places 4 and 2 and a second-order perturbation argument show that the limit is `t·κ + γ`, where `γ` is a function of the pattern without its next-to-last letter that lies in the classical limit space and splits in the same way (`LehmerPin_Final`). With the swap condition this makes `γ` a combination of the constant and `k-2` Lehmer digits (`LehmerLast`). So the limits span a space of dimension at most `k`.

## Down-degree homomesy for trapezoid posets with four rows (Electron. J. Combin. 29(2) (2022), #P2.29)

Q. V. Dao, J. Wellman, C. Yost-Wolff and S. W. Zhang conjectured (Conjecture 6.3) that the expected down-degree of an order ideal of the trapezoid poset `T(a,b)` is `ab/(a+b)` for every distribution that is symmetric under toggling antichains. They proved it for `a ≤ 3`. We prove it for `a = 4` and every `b ≥ 4`, and deduce that the down-degree is `4b/(4+b)`-mesic under rowmotion. A 2019 manuscript of the same authors states the case `a = 4` with a finite check that it does not record, so we do not claim the statement as new; the contribution is a complete proof with an explicit certificate. The case `a ≥ 5` is not treated.

```lean
theorem TrapezoidA4.expected_ddeg_eq (b : ℕ) (hb : 4 ≤ b)
    (ν : Finset (TrapElem 4 b) → ℚ) (hν : IsToggleSymmetric b ν) :
    (4 + b : ℚ) * expect ν (fun I => (ddeg I : ℚ)) = 4 * b
theorem TrapezoidA4.ddeg_mesic (b : ℕ) (hb : 4 ≤ b) (I : Finset (TrapElem 4 b))
    (hI : I ∈ ideals b) :
    (4 + b : ℤ) * (∑ J ∈ orbitOf b I, (ddeg J : ℤ)) =
      4 * b * (orbitOf b I).card
```

Files (`2,285` lines across 24 files, zero `native_decide`): `Proofs/TrapezoidA4_{Engine,Sound,Defs,Ideal,Span,Rowmotion,Slice}.lean`, `Proofs/TrapezoidA4_Row{A0–A6,B0–B7}.lean`, `Proofs/TrapezoidA4.lean`, and `Proofs/Check/TrapezoidA4.lean`, which restates nine main statements and prints the axioms of eleven theorems. The eight `RowB` files set `Elab.async false` to bound memory; no other option is changed.

**How the proof works.** An order ideal of `T(4,b)` is written by its four row lengths. The quantity `(4+b)·ddeg − 4b` is an integer combination of antichain toggles whose coefficients do not depend on the ideal: 14 one-parameter families of single cells, plus `(4−b)` times a statistic that 54 families of antichains express. Each family collapses to at most one term per ideal, so both identities depend only on gaps between row lengths truncated at a constant, and the kernel checks the finitely many cases (`7⁵` and `8⁵` gap vectors). Toggles sum to zero over every rowmotion orbit, which gives the homomesy.

## Homomesic statistics for toric promotion on a path (Math. Comp. 96 (2027), 471–508, Remark 2.1)

Toric promotion (C. Defant, [Toric promotion](https://doi.org/10.1090/proc/16079), Proc. Amer. Math. Soc. 151 (2023)) applies the toggles `τ_1, …, τ_n` to a labelling of a graph, where `τ_i` swaps the labels `i` and `i + 1` unless their vertices are adjacent. A. Adams, J. Elder, N. Lafrenière, E. McNicholas, J. Striker and A. Welch wrote that it is open whether this map exhibits homomesy with any permutation statistic. For the path we show that deleting the label `1` turns toric promotion into a cyclic relabelling of the other labels, and we derive the homomesic statistics below. This does not classify all homomesic statistics. We also formalize the known orbit length `n - 1` (Defant, Theorem 1.3, in the case of a path). Labels are `0`-based in Lean, so the label `1` is `0`.

```lean
theorem ToricPromotionPath.minimalPeriod_toric (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.minimalPeriod toric σ = n - 1
theorem ToricPromotionPath.before_toric (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (x y : Fin n)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Before (down x) (down y) (toric σ) ↔ Before x y σ
theorem ToricPromotionPath.pair_combination_homomesic_iff (hn : 3 ≤ n) (c : Fin n → Fin n → ℚ) :
    (∃ μ, IsHomomesic toric (fun σ : Equiv.Perm (Fin n) =>
        ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then c x y else 0) μ) ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 →
        (∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + d = y.1 then c x y else 0) =
          ∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + (n - 1 - d) = y.1 then c x y else 0
theorem ToricPromotionPath.pattern_translate_homomesic (hn : 3 ≤ n) {k m : ℕ} (ι ι' : Fin m → Fin k)
    (hι : StrictMono ι) (h0 : ∀ a, 0 < (ι a).1) (h0' : ∀ a, 0 < (ι' a).1)
    (hgap : ∀ a b, (ι b).1 + (ι' a).1 = (ι' b).1 + (ι a).1) (h : (Fin m → Fin m → Prop) → ℚ) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
      (h (fun a b => q.symm (ι a) < q.symm (ι b)) - h (fun a b => q.symm (ι' a) < q.symm (ι' b))) *
        patternCount q σ) 0
```

Files (`7,533` lines across 14 files, zero `native_decide`, zero `set_option` overrides): `Proofs/ToricPath_{Basic,Transfer,Values,Pairs,SymDim,GapCount,Translate,Dim,Index,Period}.lean`, `Proofs/ToricPath.lean`, and `Proofs/Check/ToricPath.lean`, `Proofs/Check/ToricPathPairs.lean`, and `Proofs/Check/ToricPathPatterns.lean`, which restate eleven statements and print their axioms.

**How the proof works.** Follow one toggle at a time and put a coin on the current label. A toggle either swaps two labels or lets one other label step across the coin, so the left-to-right order of the other labels never changes and each of them goes down by one per round. Pair statistics then depend only on the difference of the two labels modulo `n - 1`, which gives the classification. For patterns, the map `v'_1 = v_1`, `v'_(l+1) = v_l + (v_k - v_(k-1))` is a bijection on increasing value tuples that moves every index by one and all the values by the same amount.

## Sulanke's conjecture on three-row rectangular tableaux (TCS 346 (2005), 455–468; arXiv:2501.07573, Conjectures 6.7 and 6.9)

For a standard Young tableau of shape `(n,n,n)` let `b_{r,s}` be the number of `i` in row `r` such that `i+1` is in row `s`. The statistic `b₁₂ + b₂₂ + b₂₃` has the same distribution as the number of descents `b₁₂ + b₁₃ + b₂₃`, and both involutions asked for by Elizalde exist.

```lean
theorem ThreeRow.conjecture_6_9_alpha {n : ℕ} (hn : 0 < n) :
    ∃ α : SYT n → SYT n, Function.Involutive α ∧ ∀ t,
      (α t).pairs one one = t.pairs two one ∧ (α t).pairs two one = t.pairs one one ∧
      (α t).pairs one two = t.pairs two three ∧ (α t).pairs two three = t.pairs one two ∧
      (α t).pairs one three = t.pairs two two ∧ (α t).pairs two two = t.pairs one three ∧
      (α t).pairs three two = t.pairs three three ∧
      (α t).pairs three three = t.pairs three two ∧
      (α t).pairs three one = t.pairs three one

theorem ThreeRow.conjecture_6_9_delta {n : ℕ} (hn : 0 < n) :
    ∃ δ : SYT n → SYT n, Function.Involutive δ ∧ ∀ t,
      (δ t).pairs two one + 1 = t.pairs two three ∧
      (δ t).pairs two three = t.pairs two one + 1 ∧
      (δ t).pairs one two = t.pairs one two ∧ (δ t).pairs two two = t.pairs two two ∧
      (δ t).pairs three two = t.pairs three two

theorem ThreeRow.conjecture_6_7_st1 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.card {t : SYT n // t.pairs one two + t.pairs two two + t.pairs two three = k} =
      Nat.card {t : SYT n // t.des = k}
```

Files (no `native_decide`): `Proofs/ThreeRow{Defs,Mirror,Sigma,Main,Tableau}.lean` and `Proofs/Check/ThreeRow.lean`, which prints the axioms. That the number of descents has the 3-Narayana distribution is a known theorem of Sulanke and is not formalized.

**How the proof works.** Tableaux are read as ballot words in the letters 1, 2, 3 (`ThreeRowTableau`). A two-stack algorithm maps ballot words to ballot words (`ThreeRowMirror`). It is reversible because its segments form a prefix code, and every adjacent pair of the image is created by exactly one adjacent pair of the original word. Followed by reversal, it gives `α`. A second map exchanges `b₁₁` and `b₁₂ − 1` and keeps the third column (`ThreeRowSigma`); this is a word version of Elizalde's `σ₁`. Conjugating it by the first map gives `δ`.

## An involution on double-tandem walks (Bousquet-Mélou, Fusy, Raschel, arXiv:1905.04256, Section 7.2, equation (54))

A double-tandem walk has steps `N, W, SE` and their opposites `S, E, NW`. There is an involution on these walks that exchanges `xstart - xmin` and `yend - ymin` and preserves `ystart - ymin`, `xend - xmin`, the length, and the number of steps in `{N, W, SE}`. It even preserves the class of every step. A second involution exchanges `ystart - ymin` and `xend - xmin` instead.

```lean
theorem Tandem.double_tandem_involution :
    ∃ φ : Walk → Walk, Function.Involutive φ ∧ ∀ w,
      (φ w).map Step.cls = w.map Step.cls ∧
      0 - xmin (φ w) = yend w - ymin w ∧ yend (φ w) - ymin (φ w) = 0 - xmin w ∧
      0 - ymin (φ w) = 0 - ymin w ∧ xend (φ w) - xmin (φ w) = xend w - xmin w

theorem Tandem.cnt_formula (t : List Bool) (v : Quad) (n : ℕ)
    (hn : v.1 + v.2.1 + v.2.2.1 + v.2.2.2 < n) :
    cnt t v = ∑ p ∈ range n, ∑ q ∈ range n, cnt t (0, 0, q, p) * ind p q v
```

Files (no `native_decide`): `Proofs/Tandem{Local,Main}.lean` and `Proofs/Check/Tandem.lean`, which prints the axioms. `TandemMain` uses one general lemma on involutions from `Proofs/ThreeRowMain.lean`.

**How the proof works.** Walks start at the origin and are built by adding first steps. The numbers of walks with given values of the four statistics are sums of indicator functions of explicit sets, one for each pair `(p, q)`. A step class sends such an indicator function to a sum of three others (`TandemLocal`), so the property is preserved by induction. The sets are symmetric under both exchanges. Behind this is the decomposition of a tensor product of crystals of type A₂ into components; crystals are not used in the Lean files.

## Hesitating walks ending on the thick diagonal (Courtiel, Fusy, Lepoutre, Mishna, arXiv:1611.04489, Conjecture 4)

A hesitating walk is a sequence of pairs of steps `(e, 0)`, `(0, -f)`, or `(e, -f)` with `e, f ∈ {(1, 0), (0, 1)}`. For every `n` the following three sets of hesitating walks with `n` pairs that start at the origin have the same number of elements: walks in the quadrant `x, y ≥ 0` that end at the origin, walks in the octant `0 ≤ y ≤ x` that end on the axis `y = 0`, and walks in the octant that end on `x = y` or `x = y + 1`. The equality of the first two numbers was known; the third is the conjecture.

```lean
theorem Hesitating.conjecture_4 (n : ℕ) :
    Nonempty ({w : List Pair // w.length = n ∧ Stays Quadrant w ∧ pos w = 0} ≃
      {w : List Pair // w.length = n ∧ Stays Octant w ∧ (pos w).2 = 0}) ∧
    Nonempty ({w : List Pair // w.length = n ∧ Stays Quadrant w ∧ pos w = 0} ≃
      {w : List Pair // w.length = n ∧ Stays Octant w ∧
        ((pos w).1 = (pos w).2 ∨ (pos w).1 = (pos w).2 + 1)})
```

Files (no `native_decide`): `Proofs/Hesitating{Coeff,Walk}.lean` and `Proofs/Check/Hesitating.lean`, which prints the axioms.

**How the proof works.** The reflection principle writes the numbers of walks as signed sums of coefficients of powers of `(1 + x + y)(1 + 1/x + 1/y) - 1` (`cnt_octant`, `cnt_quadrant`). The sums over the axis and over the thick diagonal telescope. The two results differ by one linear combination of coefficients, and it vanishes because a derivation that kills the Laurent polynomial also kills its powers (`relation`). The proof compares cardinalities and does not give an explicit bijection.

## Hesitating walks with marked steps ending on the diagonal (Burrill, Courtiel, Fusy, Melczer, Mishna, arXiv:1506.03544, Conjecture 25)

For all `n`, `i`, `j` the hesitating walks with `n` pairs in the octant from the origin to `(i, 0)` with `j` marked steps ending on the diagonal are equinumerous with those from the origin to `(j, 0)` with `i` marked steps. Both numbers are equal to the number of hesitating walks with `n` pairs in the octant, without marks, that end at one of the points `(i + j - b, b)` with `0 ≤ b ≤ min i j`.

```lean
theorem Hesitating.conjecture_25 (n i j : ℕ) :
    Nat.card (Marked n j (i, 0)) = Nat.card (Marked n i (j, 0))

theorem Hesitating.card_marked_formula (n i j : ℕ) :
    Nat.card (Marked n j (i, 0)) = Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧
      ∃ b : ℕ, b ≤ min i j ∧ pos w = ((i : ℤ) + j - b, (b : ℤ))}
```

Files (no `native_decide`): `Proofs/HesitatingMarked.lean`, which uses `Proofs/Hesitating{Coeff,Walk}.lean` from the previous item, and `Proofs/Check/HesitatingMarked.lean`, which prints the axioms.

**How the proof works.** Marks on the steps ending on the diagonal change the boundary condition of the reflection principle on this line. The solution is a sum of shifted copies of the unmarked reflection sum (`K_eq`). For end points on the axis most of the terms cancel in pairs (`H_bottom`, `G_tail`), and the remaining sum is symmetric in `i` and `j`.

### Odd descent tops and pairs of odd letters in permutations (Conjectures 11 and 12 of Deutsch, Kitaev and Remmel)

Source: E. Deutsch, S. Kitaev, J. Remmel, *Equidistribution of (X,Y)-descents, (X,Y)-adjacent pairs, and (X,Y)-place-value pairs on permutations*, arXiv:0903.2555v1, J. Integer Seq. 12 (2009), Article 09.5.1. We use the numbering of the arXiv version; the journal version has the numbers 10 and 11. For a permutation let `T1`, `T2`, `T3` be the numbers of adjacent pairs `u v` with `u` odd and, respectively, `v` even and `v < u`; `v` odd and `u < v`; `v` odd and `v < u`. Let `S17` be the largest `i` such that `1 2 ... i` is a subsequence. Conjecture 12 says that `(T1, T2, T3, S17)` and `(T2, T1, T3, S17)` have the same distribution. Conjecture 11 is the consequence for the number of odd descent tops and the number of pairs of odd letters.

Both conjectures were first proved by S. Poddar, R. Sawant and U. Shankar, *Homogenized graphical Shi arrangements and deformed Dumont permutations*, arXiv:2603.14508 (Theorem 1.3 and Corollary 1.4), with a recursive insertion of the largest letter. The files here contain a formal proof with the same kind of insertion, and a general version: let "odd" and "even" be replaced by two disjoint sets `X` and `E` of values. The triples `(T1, T2, T3)` and `(T2, T1, T3)` have the same distribution on every symmetric group if and only if below every element of `X` there are as many elements of `E` as of `X`.

```lean
theorem symmetric_iff (hXE : ∀ v, X v → ¬ E v) :
    Balanced X E ↔ ∀ n a b c : ℕ,
      #{σ : Equiv.Perm (Fin n) | T1 X E (word σ) = a ∧ T2 X (word σ) = b ∧ T3 X (word σ) = c} =
      #{σ : Equiv.Perm (Fin n) | T1 X E (word σ) = b ∧ T2 X (word σ) = a ∧ T3 X (word σ) = c}

theorem conjecture12 (n a b c s : ℕ) :
    #{σ : Equiv.Perm (Fin n) | T1 Odd Even (word σ) = a ∧ T2 Odd (word σ) = b ∧
      T3 Odd (word σ) = c ∧ pre (word σ) = s} =
    #{σ : Equiv.Perm (Fin n) | T2 Odd (word σ) = a ∧ T1 Odd Even (word σ) = b ∧
      T3 Odd (word σ) = c ∧ pre (word σ) = s}
```

Files (no `native_decide`): `Proofs/ParityPairs.lean`, `Proofs/ParityPairsMain.lean`, and `Proofs/Check/ParityPairs.lean`, which prints the axioms.

**How the proof works.** The permutations are generated by inserting the largest letter. If one also records the number of letters of `X` that are last or are followed by a letter outside `X ∪ E` (for odd and even letters: whether the last letter is odd), then the numbers of insertions with a given effect depend only on the recorded statistics, and they are symmetric (`insX`, `insN`).

### Statistics on β(0,1)-trees (Conjecture 17 of Claesson, Kitaev and de Mier)

Source: A. Claesson, S. Kitaev, A. de Mier, *An involution on bicubic maps and β(0,1)-trees*, arXiv:1210.3219v2, Australas. J. Combin. 61 (2015), 1-18. A β(0,1)-tree is a rooted plane tree with nonnegative labels such that leaves have label 0, the label of the root is one more than the sum of the labels of its children, and the label of any other node exceeds the sum of the labels of its children by at most one. For such a tree let `root` be the label of the root, `sub` the number of children of the root, `rzero` the number of zeros on the rightmost path, and `rmod` the number of nodes on the rightmost path whose label does not exceed the sum of the labels of its children.

Conjecture 17 says that `(root, rzero)` and `(rmod, sub)` have the same joint distribution on the β(0,1)-trees with `n` nodes. It is proved here for all `n`. The joint distribution of `rzero` and `sub` is also symmetric.

```lean
theorem conjecture17 (n a b : ℕ) :
    Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.root = a ∧ T.rzero = b} =
      Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.rmod = a ∧ T.sub = b}

theorem rzero_sub_symm (n a b : ℕ) :
    Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.sub = a ∧ T.rzero = b} =
      Nat.card {T : Tree // T.IsBeta ∧ T.nodes = n ∧ T.rzero = a ∧ T.sub = b}
```

Files (no `native_decide`): `Proofs/BetaTree.lean`, `Proofs/BetaTreeMain.lean`, and `Proofs/Check/BetaTree.lean`, which prints the axioms.

**How the proof works.** Deleting the last subtree at the root gives equations for the generating functions (`F_eq`, `G_eq`, `H_eq`). The generating function of `(rmod, sub)` satisfies the equation of `(root, rzero)` (`G_eq'`), and this equation has only one solution (`F_eq_G`). The proof uses that `root` and `rmod` are equidistributed, which was proved by Claesson, Kitaev and de Mier; `root_rmod` is a separate proof with the kernel method. No explicit bijection is given.

### Symmetric statistics on di-sk trees (Conjecture 4.3 of Fu, Lin and Wang)

Source: S. Fu, Z. Lin, Y. Wang, *A combinatorial bijection on di-sk trees*, arXiv:2011.11302v2, Electron. J. Combin. 28(4) (2021), P4.48. A di-sk tree is a binary tree whose nodes are labelled `⊕` or `⊖` such that no node has the same label as its right child. For a traversal of the tree one counts the `⊕`-nodes that are visited before the first `⊖`-node. This gives `iop` (left, root, right), `riop` (right, root, left), `pop` (left, right, root), and `rpop` (right, left, root). The number of `⊖`-nodes is `omi`.

Conjecture 4.3 consists of the following three symmetries. They are proved here for all `n`.

```lean
theorem omi_riop_rpop (n k a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.riop = a ∧ T.rpop = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.rpop = a ∧ T.riop = b}

theorem omi_iop_rpop (n k a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.iop = a ∧ T.rpop = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.rpop = a ∧ T.iop = b}

theorem riop_pop (n a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.riop = a ∧ T.pop = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.pop = a ∧ T.riop = b}
```

Files (no `native_decide`): `Proofs/DiskTree.lean`, `Proofs/DiskTreeMain.lean`, and `Proofs/Check/DiskTree.lean`, which prints the axioms.

**How the proof works.** Removing the root gives linear equations for the generating functions (`F_true`, `F_false`, `G_true`, `G_false`, `H_true`, `H_false`). Each of the four statistics alone has the same generating function `E` (`E_iop`, `E_rpop`, `E_pop`). Solving the equations gives formulas that are symmetric in the two variables (`riop_rpop_formula`, `iop_rpop_formula`, `riop_pop_formula`). No explicit bijection is given.

### Divisibility of sums of Gaussian binomial coefficients (conjectures of Cigler)

Sources: J. Cigler, *Some elementary results and conjectures about q-Newton binomials* (preprint, 2015), Conjectures 3.1, 3.3 and 3.4, and *Elementary observations on Rogers-Szegö polynomials*, arXiv:1602.07850v2, Conjectures 2.1, 2.2 and 2.3. The conjectures of the second paper are the cases `r = 0` of the first two and the divisibility part of the third.

`gb Q n k` is the Gaussian binomial coefficient in the base `Q`, defined by its Pascal recursion; `gb_mul_prod` is the quotient formula. The divisibilities are in `ℤ[X]`.

```lean
theorem cigler_two_pow (k r m n : ℕ) :
    ∏ j ∈ range ((n + 1) / 2), (1 - (X : ℤ[X]) ^ (2 * j + 1)) ∣
      ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (r * j ^ 2 + m * j) * gb (X ^ 2 ^ k) n j

theorem cigler_prime {p : ℕ} (hp : p.Prime) (r m n : ℕ) :
    ∏ j ∈ range ((n + 1) / 2),
        (1 - (X : ℤ[X]) ^ ((2 * j + 1) / p ^ (2 * j + 1).factorization p)) ∣
      ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (r * j ^ 2 + m * j) * gb (X ^ p) n j

theorem cigler_two_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m n : ℕ) :
    ∏ k ∈ range n, (1 + (X : ℤ[X]) ^ ((k + 1) / p ^ (k + 1).factorization p)) ∣
      ∑ j ∈ range (n + 1), X ^ ((2 * m + 1) * j) * gb (X ^ (2 * p)) n j
```

They are special cases of `alt_dvd` (any base exponent `N`) and `pos_dvd` (any odd `N`, with an additional exponent `2 r j^2`). The other claims in Cigler's conjectures (nonnegative coefficients for `r = 0`, `m = 1`, the limits for `q → 1`, and the values of the cofactor) are not treated.

Files (no `native_decide`): `Proofs/QDivCore.lean`, `Proofs/QDivMain.lean`, and `Proofs/Check/QDiv.lean`, which prints the axioms.

**How the proof works.** Up to a unit, the sum is the value of a `q`-difference operator `Δ Q n` at a function `j ↦ x^j y^C(j,2)`. For a cyclotomic polynomial `π`, the class `Good` of functions whose differences have the expected divisibility by powers of `π` is closed under products (`Good.mul`, from the `q`-Leibniz rule), and it contains the factors that are needed (`good_pow`, `good_choose`, `good_base_one`, `good_base_neg`). This gives the multiplicity of every cyclotomic polynomial (`alt_local`, `pos_local`), and `assemble` combines them. For `r = 0` the divisibility can also be deduced from Theorem 1.1 of A. Schultz and R. Walker, J. Number Theory 133 (2013), 3717-3738.

### Contacts of lattice paths between two boundaries (Conjecture 6.7 of Elizalde and Rubey)

Source: S. Elizalde and M. Rubey, *Symmetries of statistics on lattice paths between two boundaries*, Adv. Math. 287 (2016), 347-388, arXiv:1305.2206v2, Conjecture 6.7.

A path with steps `N` and `E` is given by the set of the positions of its `N` steps. `Region m T B` says that `T` and `B` have `m` steps and the same end and that `T` is strictly above `B` between the two ends. `cnt m T B f g i j` is the number of paths `P` between `T` and `B` with `f P = i` and `g P = j`; `ec m P B` counts the common `E` steps of `P` and `B` (bottom contacts), and `nc m P T` counts the common `N` steps of `P` and `T` (left contacts).

```lean
def SumOnly (m : ℕ) (T B : Finset ℕ) : Prop :=
  ∀ i j i' j', i + j = i' + j' →
    cnt m T B (fun P => ec m P B) (fun P => nc m P T) i j =
      cnt m T B (fun P => ec m P B) (fun P => nc m P T) i' j'

theorem sumOnly_iff {m : ℕ} (hR : Region m T B) : SumOnly m T B ↔
    ∃ n, m = 2 * n ∧ (T = range n ∧ B = odds n ∨ T = evens n ∧ B = low n)
```

Here `range n` is `N^n E^n`, `odds n` is `(EN)^n`, `evens n` is `(NE)^n`, and `low n` is `E^n N^n`. The files also contain proofs of two theorems from the same paper: `cnt_top_bot` (Theorem 2.1) and `cnt_top_right` (Theorem 2.2), both only for boundaries that meet only at the ends.

The conjecture can also be deduced from published theorems on matroids: the generating function is the Tutte polynomial of a lattice path matroid (J. Bonin, A. de Mier and M. Noy, 2003), generalized Catalan matroids are determined by their Tutte polynomials (A. de Mier, thesis, 2003, Theorem 8.12), and the two boundaries are determined by the matroid up to a rotation (J. Bonin and A. de Mier, 2006). The Lean proof does not use these results. Conjecture 6.6 of the same paper is the subject of the next section.

Files (no `native_decide`): `Proofs/ContactCore.lean`, `Proofs/ContactSym.lean`, `Proofs/ContactGeo.lean`, `Proofs/ContactMain.lean`, and `Proofs/Check/Contacts.lean`, which prints the axioms.

**How the proof works.** `contact_formula` writes the generating function as a sum over all sets of steps, with the corank and the nullity as exponents. If the number of paths depends only on `i + j`, then the number of sets with given corank and nullity also depends only on the sum (`SumOnly.shift`). So there is exactly one set of rank `k` with `2k` elements for every `k`, and there are few sets of rank `k` with `2k - 1` elements (`SumOnly.extremal`). These sets form a chain, and this forces one boundary to be a staircase (`Extremal.staircase`). The number of paths is then known, and it determines the other boundary (`SumOnly.eq_low`). The converse (`sumOnly_low`) is an induction along the recursion for weighted paths.

### Equidistribution of pairs of contacts (Conjecture 6.6 of Elizalde and Rubey)

Source: S. Elizalde and M. Rubey, *Symmetries of statistics on lattice paths between two boundaries*, Adv. Math. 287 (2016), 347-388, arXiv:1305.2206v2, Conjecture 6.6. The notation is that of the previous section.

```lean
def SameDist (m : ℕ) (T B : Finset ℕ) (f g f' g' : Finset ℕ → ℕ) : Prop :=
  ∀ i j, cnt m T B f g i j = cnt m T B f' g' i j

theorem conjecture_6_6 {m : ℕ} (hR : Region m T B) : List.TFAE [
    SameDist m T B (fun P => ec m P B) (fun P => nc m P T) (fun P => ec m P B) (fun P => ec m P T),
    SameDist m T B (fun P => ec m P B) (fun P => nc m P T) (fun P => nc m P T) (fun P => nc m P B),
    SameDist m T B (fun P => ec m P T) (fun P => nc m P B) (fun P => ec m P B) (fun P => ec m P T),
    SameDist m T B (fun P => ec m P T) (fun P => nc m P B) (fun P => nc m P T) (fun P => nc m P B),
    ∃ n, m = 2 * n ∧ (T = evens n ∨ B = odds n)]
```

The implication from the first to the last statement (`equi_staircase_all`) was open. Elizalde and Rubey explain in their paper why the other implications hold.

Files (no `native_decide`): `Proofs/ContactEnd.lean`, `Proofs/ContactNeck.lean`, `Proofs/ContactSix.lean`, `Proofs/ContactTouch.lean`, `Proofs/ContactAll.lean`, and `Proofs/Check/ContactAll.lean`, which prints the axioms. They use the files of the previous section.

**How the proof works.** If (bottom, left) and (bottom, top) have the same joint distribution, then there is exactly one set of `2k` steps of rank `k` for every `k` (`Equi.oneTight`). The set for `k = 1` is a neck: a column of height one that starts and ends on the diagonal. The generating function of (bottom, top) is `(xy)^n` on the curve `x + y = xy` (`Equi.onCurve`). If the neck is at an end of the region, then the lowest coefficients on this curve show that one boundary is a staircase (`end_case`). If it is not at an end, then a lemma about sums of sets of integers (`additive`) shows that `B` or `T` touches the diagonal again right before or right behind the neck (`touchLemma`), and then the lowest coefficient on the curve cannot vanish (`no_left`, `no_right`).

### Face numbers of Tutte polytopes (Conjecture 12.1 of Konvalinka and Pak)

Source: M. Konvalinka and I. Pak, *Triangulations of Cayley and Tutte polytopes*, Adv. Math. 245 (2013), 1-33, arXiv:1108.1905, Conjecture 12.1.

```lean
def tuttePolytope (n : ℕ) (q t : ℝ) : Set (Fin n → ℝ) :=
  {x | 1 - q ≤ (Fin.cons 1 x : Fin (n + 1) → ℝ) (Fin.last n) ∧
    ∀ i : Fin n, ∀ j : Fin (n + 1), j ≤ i.castSucc →
      q * x i ≤ q * (1 + t) * (Fin.cons 1 x : Fin (n + 1) → ℝ) i.castSucc
        - t * (1 - q) * (1 - (Fin.cons 1 x : Fin (n + 1) → ℝ) j)}

theorem card_faces (n d : ℕ) {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    {F | IsExposed ℝ (tuttePolytope n q t) F ∧ F.Nonempty ∧
      finrank ℝ (vectorSpan ℝ F) = d}.ncard =
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      k.choose (2 * j) * (k - j).choose d
```

The conjecture is the cases `d = 1` and `d = 2`: `card_edges` gives `3 (n-1) 2^(n-2) + 1` edges for `n ≥ 1`, and `card_two_faces` gives `2^(n-5) (9 n^2 - 29 n + 38) - 1` two-dimensional faces for `n ≥ 2`. Faces are the nonempty exposed subsets, the polytope itself included; `isExposed_iff_isExtreme` shows that these are the nonempty convex extreme subsets.

Files (no `native_decide`): `Proofs/PolyFace.lean`, `Proofs/TutteWord.lean`, `Proofs/TuttePath.lean`, `Proofs/TutteFaces.lean`, and `Proofs/Check/TutteFaces.lean`, which prints the axioms and compares the formula with the table of Konvalinka and Pak for `n ≤ 10`.

**How the proof works.** A nonempty face of a polyhedron is given by the set of the inequalities that are active at some point, and its dimension is the dimension of the common kernel of their linear parts (`PolyFace.ncard_faces`). In the coordinates `u_i = x_i - (1 - q)` the inequalities of the Tutte polytope are `u_i ≤ a u_(i-1) + c u_j` for `j < i`, and `u_n ≥ 0`. So the active inequalities at the step `i` only depend on the places where the running minimum is attained. This gives a bijection between the faces and the words accepted by an automaton with two states (`act_iff`, `code_inj`), and the dimension is the number of free steps (`finrank_code`). The words are counted with the binomial theorem in `Proofs/TutteWord.lean`.

### Fibers of the type-B stack-sorting map (Conjectures 9.1 and 9.2 of Defant)

Source: C. Defant, *Stack-sorting for Coxeter groups*, Comb. Theory 2 (2022), no. 1, Paper No. 18, arXiv:2104.03215, Conjectures 9.1 and 9.2.

```lean
def IsB (n : ℕ) (w : Equiv.Perm (Fin (2 * n))) : Prop := ∀ i, w (rev n i) = rev n (w i)

abbrev Fiber (n : ℕ) (v : Fin n → ℤ) := { w : Equiv.Perm (Fin (2 * n)) // IsB n w ∧ sB n w = v }

theorem even_card_fiber (n : ℕ) (hn : Odd n) (v : Fin n → ℤ) :
    Even (Fintype.card (Fiber n v))

theorem card_fiber_ne_one (n : ℕ) (hn : Odd n) (v : Fin n → ℤ) :
    Fintype.card (Fiber n v) ≠ 1
```

For odd `n`, every element of the hyperoctahedral group `B_n` has an even number of preimages under the type-B stack-sorting map. `sB n w` is the left half of the image of `w`, written with the values `-n, ..., -1, 1, ..., n`. The map is defined by the postorder reading of the decreasing permutree (Equation (4) of the paper); the equality with the definition by lattice congruences is not formalized.

Files (no `native_decide`): `Proofs/StackB.lean`, `Proofs/StackBOrder.lean`, `Proofs/StackBTree.lean`, `Proofs/StackBBlocks.lean`, `Proofs/StackBMain.lean`, and `Proofs/Check/StackB.lean`, which prints the axioms and checks two steps of an orbit from the paper.

**How the proof works.** The right-to-left minima `c_i` cut the left half into blocks `B_i c_i`. The left half of the image is a product of chunks, one for each block, in the order of decreasing `|c_i|`, and each chunk is `c_i` followed by the preorder reading of the increasing tree of `B_i`, or the mirror image of this (`sBf_eq_out`). If `n` is odd, some block has odd size. In the last one for which the total size of the blocks from it on is odd, we change the sign of `c_i` if `B_i` is empty, and otherwise swap the children of a node with one child (`T.hop`). This is an involution without fixed points on every fiber.

### Entangled threads of snow leopard permutations (Conjecture 5.8 of Egge and Rubin)

Source: E. S. Egge and K. Rubin, *Snow leopard permutations and their even and odd threads*, Discrete Math. Theor. Comput. Sci. 18 (2016), no. 2, Paper No. 5, arXiv:1508.05310, Conjecture 5.8.

```lean
def Entangled (a : Option (List ℕ)) (b : List ℕ) : Prop :=
  ∃ p, IsSnow p ∧ evenThread p = a ∧ oddThread p = b

def IsMotzkinProduct (n : ℕ) : Prop := ∃ s : List ℕ, n = (s.map motzkin).prod

theorem card_odd_threads (a : Option (List ℕ)) (h : ∃ b, Entangled a b) :
    IsMotzkinProduct {b | Entangled a b}.ncard

theorem card_even_threads (b : List ℕ) (h : ∃ a, Entangled a b) :
    IsMotzkinProduct {a | Entangled a b}.ncard
```

The number of odd threads entangled with a given even thread, and the number of even threads entangled with a given odd thread, are products of Motzkin numbers. `IsSnow` is the recursive description of the snow leopard permutations of odd length (Theorem 3.1 of the paper, a result of Caffrey, Egge, Michel, Rubin, and Ver Steegh); its equivalence to the original definition is not formalized. `none` is the antipermutation. `card_o_node` and `card_e_node` give explicit formulas.

Files (no `native_decide`): `Proofs/SnowSeries.lean`, `Proofs/SnowThread.lean`, `Proofs/SnowMain.lean`, and `Proofs/Check/Snow.lean`, which prints the axioms and checks Example 3.7 of the paper.

**How the proof works.** A snow leopard permutation is encoded by a binary tree and is determined by its two threads (`eo_inj`), so the numbers count the trees with a given thread. The skew-indecomposable parts of an odd thread give a product (`card_o_node`). The parts of an even thread form a word with letters "1" and "longer part", and the trees with this word are given by a grammar. The counting functions of this grammar satisfy the recursion for Motzkin paths, where a longer part has the effect of a level step of length two at a fixed place (`Gr.closed`).

### Dexter upper ideals and modern Tamari intervals (Conjecture 6.4 of Chapoton)

Source: F. Chapoton, *Some properties of a new partial order on Dyck paths*, Algebr. Comb. 3 (2020), no. 2, 433-463, arXiv:1809.10981, Conjecture 6.4.

```lean
def Cover (w w' : DyckWord) : Prop :=
  ∃ (A C : List DyckStep) (y : DyckWord) (i : ℕ), 0 < i ∧ (C = [] ∨ ∃ C', C = 𝐮 :: C') ∧
    w.toList = A ++ List.replicate i 𝐝 ++ y.nest.toList ++ C ∧
    w'.toList = A ++ y.nest.toList ++ List.replicate i 𝐝 ++ C

def DexterLE : DyckWord → DyckWord → Prop := ReflTransGen Cover

def Modern (s t : T) : Prop := Tam s t ∧ Tam (node s nil) (node nil t)

theorem chapoton_conjecture (w : DyckWord) :
    {w' | DexterLE w w'}.ncard = {t | Modern (kap w) t}.ncard
```

The size of the upper ideal with minimum `w` in the dexter order is the number of modern intervals with minimum `κ(w)` in the Tamari lattice. `DyckWord` is Mathlib's type of Dyck words, `T` is the type of binary trees, `Tam` is the reflexive transitive closure of right rotation, and `Modern s t` says that `[s, t]` and its rise are intervals. `kap` is Chapoton's bijection; `kap_zero`, `kap_nest`, and `kap_add_nest` are its recursive definition, and `kap_bijective` says that it is a bijection.

Files (no `native_decide`): `Proofs/DexTree.lean`, `Proofs/DexTam.lean`, `Proofs/DexCount.lean`, `Proofs/DexMain.lean`, and `Proofs/Check/Dexter.lean`, which prints the axioms.

**How the proof works.** Dyck paths and binary trees are both read as finite sequences of smaller objects of the same kind, and `κ` becomes the recursive reversal of sequences. Both numbers are the value at 1 of a polynomial `P w` that is defined by recursion with the operator `x^k ↦ x + ⋯ + x^(k+1)` (`d_eq` for the dexter order, `G_kappa` and `card_modern` for the Tamari lattice).

### Five conjectures of Elizalde, Troyka, and Zhuang (Conjectures 5.2-5.6)

Source: S. Elizalde, J. M. Troyka, and Y. Zhuang, *Statistics on clusters and r-Stirling permutations*, J. Comb. 15 (2024), no. 3, 319-359, arXiv:2209.12436, Conjectures 5.2-5.6.

```lean
theorem conjecture_5_2 {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    4 * ({l | IsStirling r k l ∧ ascPlat l = 1}.ncard : ℤ) = (3 ^ k - 2 * k - 1) * r

theorem conjecture_5_3 {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    {l | IsStirling r k l ∧ leftAscPlat l = k}.ncard =
      ∏ j ∈ Finset.range k, ((r - 2) * j + 1)

theorem conjecture_5_4 {k : ℕ} (hk : 1 ≤ k) :
    {l | IsStirling 3 k l ∧ leftAscPlat l = k - 1}.ncard = k.factorial * k.choose 2

theorem conjecture_5_5 (n : ℕ) :
    {π : Equiv.Perm (Fin n) | ¬ Occurs (pat 3) π ∧ des π⁻¹ + 2 = n}.ncard + n + 2 =
      Nat.fib (n + 3)

theorem conjecture_5_6 {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ({π : Equiv.Perm (Fin n) | ¬ Occurs (pat m) π ∧ pk π⁻¹ = 0}.ncard : ℤ) =
      ∑ j ∈ range ((n - 1) / (m - 1) + 1), (-1) ^ j *
        ((n - (m - 2) * j - 1).choose (n - (m - 1) * j - 1) : ℤ) * 2 ^ (n - (m - 1) * j - 1)
```

`IsStirling r k l` says that the word `l` is an r-Stirling permutation of order `k`; `ascPlat` and `leftAscPlat` are the numbers of ascent-plateaus and left ascent-plateaus. The paper states Conjectures 5.2-5.4 also for inverse clusters; that this version is equivalent is Theorem 1.1 of the paper and is not formalized. `Occurs (pat m) π` says that `π` contains the consecutive pattern 2134...m, and `des` and `pk` are the numbers of descents and peaks.

Files (no `native_decide`): `Proofs/StirIns.lean` (Conjectures 5.2-5.4), `Proofs/PermWord.lean` (Conjectures 5.5 and 5.6), and `Proofs/Check/Stirling.lean`, which prints the axioms.

**How the proof works.** Inserting the largest letter gives recurrences for the coefficients of the generating polynomials, and the three formulas follow by induction. A permutation whose inverse has no peak, or exactly n - 2 descents, is encoded by a subset of the positions, and avoiding the pattern becomes the condition that no element `i` of the subset is followed by `l - 1` nonelements. These subsets satisfy a linear recurrence (`cnt_succ`).

### The greedy Tamari posets (conjectures of Bousquet-Mélou, Chapoton, and Chenevière)

Sources: M. Bousquet-Mélou and F. Chapoton, *Intervals in the greedy Tamari posets*, Comb. Theory 4 (2024), no. 1, arXiv:2303.18077, Section 1; C. Chenevière, *Enumerative study of intervals in lattices of Tamari type*, Ph.D. thesis, 2023 (tel-04255439), Conjecture 7.2.4 and the conjecture after Proposition 7.2.7.

```lean
theorem Dexter.greedy_anti_iso_dexter (n : ℕ) :
    ∃ f : {w : DyckWord // w.semilength = n} ≃ {w : DyckWord // w.semilength = n},
      ∀ w w', GreedyLE w.1 w'.1 ↔ DexterLE (f w').1 (f w).1

theorem Greedy.greedy_joinSemilattice (hδ : ∀ i, 1 ≤ i → i ≤ n → δ i ≤ ν i) :
    ∃ L : SemilatticeSup (NuPath ν n), ∀ a b, L.le a b ↔ GTam δ a b
```

`GreedyLE` and `DexterLE` are the greedy Tamari order and the dexter order on Mathlib's `DyckWord`. `NuPath ν n` is the type of lattice paths weakly above `E^(ν 0) N E^(ν 1) ⋯ N E^(ν n)` with the same endpoints, and `GTam δ` is the greedy alt ν-Tamari order for the increment vector `δ`: the reflexive transitive closure of the moves that exchange an east step with the union of all consecutive δ-excursions that follow it.

Files (no `native_decide`): `Proofs/GrDex.lean` (it imports `Proofs/DexMain.lean`), `Proofs/GrCode.lean`, `Proofs/GrWord.lean`, `Proofs/GrStack.lean`, `Proofs/GrMain.lean`, and `Proofs/Check/Greedy.lean`, which prints the axioms.

**How the proof works.** Dyck paths are encoded by binary trees with `x 1 y 0 ↦ node x y`, and the left-right symmetry of binary trees exchanges the greedy moves with the reversed dexter moves (`gstep_iff`). For the joins, a path is read with a stack, and its code says in which row each slot of the stack is closed. The order is described by a condition on codes (`gtam_iff`), and this condition gives a formula for the join (`join`).

### Pop shuffle queues of the in-shuffle and the Monge shuffle (Dimitrov's conjecture)

Source: S. Dimitrov, *Sorting by shuffling methods and a queue*, Electron. J. Combin. 29(3) (2022), P3.23, arXiv:2103.04332, Conjecture 5.11 (Conjecture 30 in the journal version).

```lean
theorem ShQ.wilf_pop_equivalent (n : ℕ) :
    (SortSet inShuffle n).ncard = (SortSet mongeShuffle n).ncard

theorem ShQ.card_rec (n : ℕ) :
    (SortSet inShuffle (n + 5)).ncard + 3 * (SortSet inShuffle (n + 2)).ncard +
        (SortSet inShuffle (n + 1)).ncard =
      (SortSet inShuffle (n + 4)).ncard + 4 * (SortSet inShuffle (n + 3)).ncard +
        2 * (SortSet inShuffle n).ncard
```

`SortSet σ n` is the set of permutations of `1, …, n` that the pop shuffle queue with the permutations `σ m` can sort. The device is defined by its operations push, shuffle, and pop (`Step`): a pop empties the queue, and two shuffles in a row are not allowed. The sets are finite (`sortSet_finite`), and `card_init` gives the values 1, 1, 2, 3, 7 for `n = 0, …, 4`.

Files (no `native_decide`): `Proofs/ShCore.lean`, `ShFirst.lean`, `ShLate.lean`, `ShComb.lean` (in-shuffles of two different sizes), `ShRuns.lean`, `ShLast.lean`, `ShIn.lean` (normal forms), `ShQueue.lean`, `ShDev.lean` (the device), `ShMain.lean`, `ShCount.lean`, and `Proofs/Check/PopShuffle.lean`, which prints the axioms.

**How the proof works.** Every iteration can be replaced by a normal form: a sequence of blocks in which the last shuffle of a block is not superfluous. For both methods, different normal forms sort different permutations, so the two numbers are equal to the number of normal forms. The main step is `no_agree`: for the in-shuffle, the final positions of the cards determine the size of the last block. It compares repeated doubling modulo two decreasing sequences of odd moduli.

### Palindrome pairs in Arnoux–Rauzy words (a generalization of Borchert and Rampersad's conjecture)

Source: A. Borchert and N. Rampersad, *Words with many palindrome pair factors*, Electron. J. Combin. 22(4) (2015), P4.23, arXiv:1509.05396, Conjecture 20: the Tribonacci word does not have property PP. A word has property PP if for infinitely many `n` all its factors of length `n` are concatenations of two palindromes.

```lean
theorem PalPair.finite_PP {d w : ℕ → α} (hw : Directed d w) (hd : Recur d) {i j k : ℕ}
    (hij : d i ≠ d j) (hik : d i ≠ d k) (hjk : d j ≠ d k) :
    {n | ∀ u, Fac w u → u.length = n → PP u}.Finite

theorem PalPair.bon_iff (m n : ℕ) :
    (∀ u, Fac (bon m) u → u.length = n → PP u) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4
```

The first theorem says that no standard episturmian word has property PP if at least three letters occur in its directive sequence `d` and each of them occurs infinitely often. This covers the standard Arnoux–Rauzy words over at least three letters. `exists_directed` shows that every `d` has such a word. In the second theorem, `bon m` is the `k`-bonacci word for `k = m + 3`, so `m = 0` is the Tribonacci word.

The Tribonacci case, and so the conjecture itself, is not new: a proof with the same four lengths has been public since 2026-12-19 in [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/main/targets/borchert-rampersad-1509.05396-tribonacci-pp/PROOF.md). A Zenodo record of Z. He (10.5281/zenodo.25066848, December 2026), which Zenodo removed on 2026-12-18, is reported to have contained this case too, with a proof by finite automata; we could not read it. We did not find the general theorem, or the case `k ≥ 4`, elsewhere.

Files (no `native_decide`): `Proofs/PpCore.lean`, `Proofs/PpWord.lean`, `Proofs/PpMain.lean`, and `Proofs/Check/PalPair.lean`, which prints the axioms.

**How the proof works.** The map `T a u = psi a u ++ [a]` commutes with reversal, and the palindromic prefixes are `T d₁ (T d₂ (⋯ []))`. If `s` is not a palindrome and no word `s x ⋯ x` is a palindrome pair, then `T a s` has the same property (`Good.T`). For every length there is such a word to start with: a prefix that is cut inside the image of a letter (`good_of_cut`), or a shifted central word (`good_shift`).

### Two conjectures on double descents (Conjectures 6.2 and 6.3 of Zhu)

Source: C. Zhu, *Enumerating permutations and rim hooks characterized by double descent sets*, arXiv:1910.12818, Conjecture 6.2. Let `dd i n` be the number of permutations `w` of `n` letters such that `i` is the only place with `w (i - 1) > w i > w (i + 1)`. The conjecture says that for `2 ≤ i < n / 2` one has `dd i n > dd (i + 1) n` if `i` is even and `dd i n < dd (i + 1) n` if `i` is odd (the "down up down up" conjecture). Conjecture 6.3 says that the quotients `r i = dd i n / dd (i + 1) n` satisfy `r i > r (i + 2)` for even `i` and `r i < r (i + 2)` for odd `i`, if `2 (i + 1) < n`. We prove the first conjecture. The second one is false for `i = 2`, `n = 7`, and we prove it in all other cases with `i ≥ 2`.

```lean
theorem DoubleDescent.down_up_down_up (i n : ℕ) (hi : 2 ≤ i) (hn : 2 * i < n) :
    (Even i → dd (i + 1) n < dd i n) ∧ (Odd i → dd i n < dd (i + 1) n)

theorem DoubleDescent.quotient_pattern (i n : ℕ) (hi : 2 ≤ i) (hn : 2 * (i + 1) < n)
    (h : ¬(i = 2 ∧ n = 7)) :
    (Even i → dd (i + 1) n * dd (i + 2) n < dd i n * dd (i + 3) n) ∧
    (Odd i → dd i n * dd (i + 3) n < dd (i + 1) n * dd (i + 2) n)

theorem DoubleDescent.quotient_exception :
    dd 2 7 = 426 ∧ dd 3 7 = 363 ∧ dd 4 7 = 462 ∧ dd 5 7 = 363
```

K. Hänni (arXiv:2011.14360, Theorem 5.7) proved the inequalities of Conjecture 6.2 for the first few `i` and all sufficiently large `n`, by numerical integration. We found no other proof (search on 2026-12-26).

Files (no `native_decide`): `Proofs/DdSeq.lean`, `Proofs/DdSign.lean`, `Proofs/DdCount.lean`, `Proofs/DdMain.lean`, `Proofs/DdRatio.lean`, and `Proofs/Check/DoubleDescent.lean`, which prints the axioms. The numerical estimates are checked in `ℚ` by `decide +kernel`.

**How the proof works.** Let `f n` be the proportion of permutations of `n` letters without double descents, and let `s n = f (n - 1) / f n`. An alternating sum over the lengths of decreasing blocks gives `(dd i n - dd (i + 1) n) / n!` as a double sum of the terms `c j * c k / (j + k + 3)! * f (p - j) * f (q - k) * (s (p - j) - s (q - k))` with `p = i - 1`, `q = n - i - 1`, and `c = 1, -1, 0, 1, -1, 0, ...` (`dd_eq`, `E_split`). The differences of consecutive `s n` alternate in sign and shrink by a factor between 0.47 and 0.53 (`Inv.step`, `kap`). So the four terms with `j, k ≤ 1` determine the sign if `p ≥ 9` (`sign_large`). For `p ≤ 8` there is a finite check for `q ≤ 25` and an interval estimate for `q ≥ 26`. For the quotients, `E_bd` gives an upper and a lower bound for the double sum from its ten leading terms (`ratio_large`), and the small cases are treated as before (`ratio_small`, `G4_0`, ..., `G4_7`).

### The cost of elements of affine type B (Conjecture 4.2 of Lewis and Tenner)

Source: J. B. Lewis and B. E. Tenner, *Bargain hunting in a Coxeter group*, Ann. Comb. 28 (2024), 961–976, arXiv:2302.04404, Conjecture 4.2. An affine signed permutation is a bijection `w` of `ℤ` with `w (-i) = -w i` and `w (i + (2n + 2)) = w i + (2n + 2)`; it is in affine type B if the number of `i > 0` with `w i < 0` is even. Its total displacement is `dis w = Σ |w i - i|` over `1 ≤ i ≤ n`. A transposition `t` costs `dis t / 2`, and the cost of `w` is the smallest total cost of a factorization into transpositions of the group. The conjecture gives this cost as `dis w / 2 + bl_C w - bl_B w`. We prove it.

```lean
theorem Bargain.affine_B_cost {n : ℕ} {w : Equiv.Perm ℤ} (hw : InB n w) :
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTransp n t) ∧ l.prod = w ∧ cost n l = c}
      ((dis n w : ℚ) / 2 + blC n w - blB n w)
```

Here `blC` is one plus the number of `j` in `[1, n - 1]` such that `w` maps `±[j]` to itself, and `blB` counts only those `j` for which the number of negative values on `[1, j]` is even. We found no earlier proof (search on 2026-12-26).

Files (no `native_decide`): `Proofs/BhBase.lean`, `Proofs/BhLow.lean`, `Proofs/BhStep.lean`, `Proofs/BhUp.lean`, `Proofs/BhMain.lean`, and `Proofs/Check/Bargain.lean`, which prints the axioms.

**How the proof works.** Let `phi w` be `dis w` plus twice the number of bad `j` (those counted by `blC` but not by `blB`). Lower bound: a transposition `t` changes `phi` by at most `dis t`, because every new bad `j` is paid for by the slack in a triangle inequality (`newbad`, `phi_mul`). Upper bound: for every `w ≠ 1` an explicit transposition `t` satisfies `phi (w * t) + dis t ≤ phi w` (`step`; the cases are `caseA`, `caseB0`, `caseB1`, `caseB2`).

### The cost of elements of affine type D (Conjecture 4.3 of Lewis and Tenner)

Source: J. B. Lewis and B. E. Tenner, *Bargain hunting in a Coxeter group*, Ann. Comb. 28 (2024), 961–976, arXiv:2302.04404, Conjecture 4.3. Affine type D consists of the affine signed permutations `w` (see the previous section) for which the numbers of `i > 0` with `w i < 0` and of `i > n + 1` with `w i < n + 1` are even. The conjecture says that the cost of `w` is at least `dis w / 2` and at most `dis w`, and that it is `dis w` if and only if the window of `w` is `[1, ..., i - 1, i + 2k(2n + 2), i + 1, ..., n]`. We prove it for all `n ≥ 2` (for `n = 1` the group has no transpositions).

```lean
theorem Bargain.affine_D_cost {n : ℕ} {w : Equiv.Perm ℤ} (hn : 2 ≤ n) (hw : InD n w) : ∃ m : ℚ,
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTrD n t) ∧ l.prod = w ∧ cost n l = c} m ∧
    (dis n w : ℚ) / 2 ≤ m ∧ m ≤ dis n w ∧
    (m = dis n w ↔ ∃ i ∈ Icc (1 : ℤ) n, ∃ k : ℤ, w i = i + 2 * k * (2 * n + 2) ∧
      ∀ j ∈ Icc (1 : ℤ) n, j ≠ i → w j = j)
```

The definition `InD` counts the `i < n + 1` with `w i > n + 1` in the second condition; `ncard_mid` shows that this is the same number. We found no earlier proof (search on 2026-12-26).

Files (no `native_decide`): `Proofs/BdBase.lean`, `Proofs/BdMove.lean`, `Proofs/BdTerm.lean`, `Proofs/BdMain.lean`, and `Proofs/Check/BargainD.lean`, which prints the axioms. They use the files `Proofs/Bh*.lean` of the previous section.

**How the proof works.** Lower bounds: a transposition changes `dis w` by at most twice its cost and every `|w i - i|` by at most its cost (`Cost.low`); the second bound gives the equality case. Upper bound: induction on `dis w`. A pair of different classes that moves in the right direction (`fstep`), two sign changes (`sgn`), or a translation of one class (`tstep`) reduces `w`. If none of these is possible, then at most two places leave the window (`innerA`), the evenness conditions leave two shapes, and explicit products of two or three transpositions lead to an element that permutes the window (`coreA`, `coreB`, `inner`).

### A formula for the cost of elements of affine type D (Question 4.4 of Lewis and Tenner)

Source: the same paper, Question 4.4: is there a formula for the cost of `w` in affine type D? The definitions `InD`, `IsTrD`, and `cost` are those of the previous section. For `0 ≤ j ≤ n`, the cut `j` is the place between `j` and `j + 1`, and its images under `z ↦ -z` and `z ↦ z + (2n + 2)` are cuts, too. `cr n j x y` is the number of images of the cut `j` between `x` and `y`, and `crs n w j` is the sum of `cr n j i (w i)` over `1 ≤ i ≤ n`. `Keeps n w j` says that `w` maps `[-j, j]` to itself or `[j + 1, 2n + 1 - j]` to itself. Then

```lean
noncomputable def Bargain.costD (n : ℕ) (w : Equiv.Perm ℤ) : ℕ :=
  ∑ j ∈ range (n + 1), max (crs n w j / 2 + if Keeps n w j ∧ Odd (crs n w j / 2) then 1 else 0)
    ((Icc (1 : ℤ) n).sup fun i => cr n j i (w i))

theorem Bargain.affine_D_formula {n : ℕ} {w : Equiv.Perm ℤ} (hn : 2 ≤ n) (hw : InD n w) :
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTrD n t) ∧ l.prod = w ∧ cost n l = c}
      (costD n w)
```

We found no earlier formula (search on 2026-12-26).

Files (no `native_decide`): `Proofs/AdBase.lean`, `Proofs/AdCut.lean`, `Proofs/AdStep.lean`, `Proofs/AdPair.lean`, `Proofs/AdMain.lean`, `Proofs/AdFormula.lean`, and `Proofs/Check/BargainF.lean`, which prints the axioms. They use the files of the two previous sections.

**How the proof works.** `rg n q z` numbers the regions between the images of a cut, and the sum of `rg n q z` over all cuts is `z` (`sum_rg`). Lower bound: a transposition of `x` and `y` changes the contribution of each cut by at most the number of its images between `x` and `y` (`low_cut`). Upper bound: for every `w ≠ 1` there is a transposition that reaches this bound for all cuts at the same time (`exists_step`). If no class makes more than half of the crossings of a cut, it exchanges a pair `x < y` with `w y ≤ x` and `y ≤ w x` for which `w x - w y` is largest (`pairN`). Otherwise the class with more than half of the crossings makes a step to the next place of another class, or it is exchanged with the class that goes farthest over its place (`pairS`).

### Heights of elements of the affine groups of types B, C, and D (Question 4.8 of Lewis and Tenner)

Source: J. B. Lewis and B. E. Tenner, *Disarray, reduced words, and 321-avoidance in George groups*, Monatsh. Math. (2026), arXiv:2404.06379, Question 4.8: "Is there a nice combinatorial formula for the height of elements of S^B_n with respect to the type C root system? What about for elements of S̃^C_n with respect to the other crystallographic root systems for this group?" The height of a reflection is the sum of the coefficients of its root in the simple roots, and the height of `w` is the smallest sum of heights of a factorization into reflections. The article answers the question for the root system in which both end roots are short: the height is `dis w / 2`.

Finite case: `Fin' n w` says that `w` is a signed permutation of `{-n, ..., n}`, `neg n w j` is the number of `i` with `j < i ≤ n` and `w i < 0`, and `oddc n w` is the number of `1 ≤ j < n` such that `w` maps `[-j, j]` to itself and `neg n w j` is odd. `htC` is the height with respect to the root system of type C.

```lean
theorem Bargain.finite_C {n : ℕ} {w : Equiv.Perm ℤ} (hn : 2 ≤ n) (h : Fin' n w) :
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRfB n t) ∧ l.prod = w ∧
      (l.map (htC n)).sum = c}
      ((dis n w : ℚ) / 2 - (neg n w 0 / 2 : ℕ) + oddc n w)
```

Affine case: each of the two ends of the diagram has a type: `short`, `long`, or `even` (no sign changes at this end; this gives the groups of affine types B and D). `InG a b n w` says that `w` is in the group with ends `a` and `b`, `IsRf a b n t` that `t` is a reflection of this group, and `coef a b n t j` is the coefficient of `t` at the cut `j`. The height of `t` is the sum of `c j * coef a b n t j`, where `c j = 1` except `c j = 1/2` at a long end and `c j = 0` at an even end.

```lean
theorem Bargain.height_formula {n : ℕ} {w : Equiv.Perm ℤ} {a b : End} (hn : 2 ≤ n)
    (hab : a ≠ .short ∨ b ≠ .short) (hw : InG a b n w) :
    (∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) ∧ l.prod = w ∧
      ∀ j ≤ n, (l.map fun t => coef a b n t j).sum = htf a b n w j) ∧
    ∀ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRf a b n t) → l.prod = w →
      ∀ j ≤ n, htf a b n w j ≤ (l.map fun t => coef a b n t j).sum
```

So one factorization is optimal for all cuts at the same time, and `Bargain.weighted_height` gives the smallest height for all nonnegative weights `c j`. If no end is short, then `htf` is the summand of the formula for affine type D in the previous section. If exactly one end is short, then the maximum is not needed, and only the side of the other end counts for the correction term. We found no earlier formula (search on 2026-12-26). That `c j` and `coef` give the root heights is not formalized; `scripts/bargain/roots.py` compares them with the coefficients of the roots for n = 3, 4, 5.

Files (no `native_decide`): `Proofs/RhLow.lean`, `Proofs/RhShort.lean`, `Proofs/RhLong.lean`, `Proofs/RhMain.lean`, `Proofs/RhFin.lean`, and `Proofs/Check/HeightF.lean`, which prints the axioms. They use the files of the three previous sections.

### Root heights, depth, and short braids (Question 4.7 of Lewis and Tenner, Question 6.5 of Bagno, Biagioli, Novick, and Woo)

Sources: J. B. Lewis and B. E. Tenner, *Disarray, reduced words, and 321-avoidance in George groups*, Monatsh. Math. 211 (2026), 417–435, arXiv:2404.06379, Question 4.7; E. Bagno, R. Biagioli, M. Novick, and A. Woo, *Depth in classical Coxeter groups*, J. Algebraic Combin. 44 (2016), 645–676, arXiv:1507.01180, Question 6.5.

Lewis and Tenner show for a crystallographic Coxeter group: if the smallest total root height of a factorization of `w` into reflections is the length of `w`, then no reduced word for `w` has a factor `s r s` with `s (α_r) = α_r + α_s`. They ask whether the converse is true. It is. `A` is a symmetrizable generalized Cartan matrix, words in the simple reflections act on the root lattice, `Red A w` says that no shorter word acts in the same way, `Good A w` says that no reduced word for the element of `w` has a factor `s r s` with `A s r = -1`, and `IsRefl A t β` says that `t` is a reflection with the positive root `β`.

```lean
theorem GoodWord.height_eq_length_iff (h : Cartan A d) {w : List ι} (hr : Red A w) :
    Good A w ↔ IsLeast {c : ℤ | ∃ l : List (((ι → ℤ) → ι → ℤ) × (ι → ℤ)),
      (∀ p ∈ l, IsRefl A p.1 p.2) ∧ comp l = act A w ∧ (l.map fun p => ht p.2).sum = c}
      w.length
```

`GoodWord.good_count` is stronger: for a good element the bound holds for every simple root separately. That the action on the root lattice is a faithful action of the Coxeter group is a standard fact and is not formalized.

Bagno, Biagioli, Novick, and Woo ask whether the depth of every element of a Coxeter group is realized by a factorization into reflections whose lengths sum up to the length of the element. The answer is no. In the affine symmetric group with generators `0, 1, 2` the element `0120120` has length 7 and depth at most 6, and every factorization into reflections whose lengths sum up to 7 has total depth 7.

```lean
theorem GoodWord.depth_not_reduced : Red A2 w7 ∧ w7.length = 7 ∧
    (∃ l : List (List (Fin 3) × Fin 3),
      act A2 (l.map fun p => p.1 ++ p.2 :: p.1.reverse).flatten = act A2 w7 ∧
        (l.map fun p => p.1.length + 1).sum = 6) ∧
    ∀ l : List (List (Fin 3)), (∀ v ∈ l, Red A2 v ∧ ∃ u i, act A2 v = act A2 (u ++ i :: u.reverse)) →
      act A2 l.flatten = act A2 w7 → (l.map List.length).sum = 7 →
        (l.map fun v => (v.length + 1) / 2).sum = 7
```

We found no earlier answers (search on 2026-12-26). `scripts/bargain/q47.py`, `ex65.py`, and `dpA2.py` are numerical checks.

Files (no `native_decide`): `Proofs/WoBase.lean`, `Proofs/WoPos.lean` (every root is nonnegative or nonpositive), `Proofs/WoDel.lean` (deletion of letters), `Proofs/WoMain.lean`, `Proofs/WoDepth.lean`, and `Proofs/Check/ShortBraid.lean`, which prints the axioms.

### Ultra log-concave gamma polynomials (a sharper form of a theorem of Brändén, Ferroni, and Jochemko)

Sources: P. Brändén, L. Ferroni, and K. Jochemko, *Preservation of inequalities under Hadamard products*, Trans. Amer. Math. Soc. (2026), arXiv:2408.12386v2, Theorem 3.4; C. Defant, M. Engen, and J. A. Miller, *Stack-sorting, set partitions, and Lassalle's sequence*, J. Combin. Theory Ser. A 175 (2020), 105275, arXiv:1809.01340, Conjecture 7.1.

Write `h(x) = ∑ γ_k x^k (1+x)^(n-2k)`. Brändén, Ferroni, and Jochemko show that `h` is ultra log-concave of order `n` if `γ` is ultra log-concave of order `⌊n/2⌋`. The weaker hypothesis of order `n` suffices, and order `n + 1` does not: `γ = (1, 50, 1000)` is a counterexample for `n = 4`.

```lean
theorem GammaULC.gamma_ulc (n : ℕ) (g : ℕ → ℝ) (hs : ∀ k, n < 2 * k → g k = 0) (hg : IsULC n g) :
    IsULC n fun a => (gammaPoly n g).coeff a

theorem GammaULC.order_sharp : IsULC 5 exG ∧ ¬ IsULC 4 fun a => (gammaPoly 4 exG).coeff a
```

The second result is about the array `fr d m k` with `fr d 0 k = 1`, `fr d (m+1) 0 = 0`, and `fr d (m+1) (k+1) = fr d (m+1) k + d k * fr d m (k+2)`. It is log-concave along antidiagonals if `d` is positive and decreasing.

```lean
theorem GammaULC.fr_antidiag (hd : ∀ j, 0 < d j) (hm : ∀ j, d (j + 1) ≤ d j) (m : ℕ) : ∀ k,
    fr d (m + 2) k * fr d m (k + 2) ≤ fr d (m + 1) (k + 1) ^ 2
```

Both together give a proof without numerical estimates of Conjecture 7.1 of Defant, Engen, and Miller. **This conjecture was first proved by Cinna Davis on 2026-11-25** ([solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/defant-engen-miller-lassalle)), with interval arithmetic, and a formal proof of the full statement about permutations is in [open-math-agents](https://github.com/lefttosolve2/open-math-agents). `row N` is the part of degree `2N` of `K(z) K(w) / K(z+w)` at `w = 1`, where `K(z) = J_1(2z)/z`. That `a! (2N-a)!` times its coefficient of `x^a` is the number of uniquely sorted permutations of length `2N+1` with first entry `a+1` is cited and not formalized here.

```lean
theorem GammaULC.row_ulc (N : ℕ) : IsULC (2 * N) fun a => (row N).coeff a
```

We found no earlier proof of the first two results (search on 2026-12-26). `scripts/gamma/point.py`, `order.py`, `product.py`, and `sorted.py` are numerical checks.

Files (no `native_decide`): `Proofs/GuGamma.lean`, `Proofs/GuWeight.lean`, `Proofs/GuPoint.lean`, `Proofs/GuMain.lean`, `Proofs/GuFrac.lean`, `Proofs/GuBessel.lean`, and `Proofs/Check/GammaULC.lean`, which prints the axioms.

### Two conjectures of Shen on orbits related to the Kolakoski sequence

Source: B. Shen, *The Kolakoski sequence and related conjectures about orbits*, Exp. Math. 29 (2020), no. 1, 54-65, arXiv:1702.08156, Conjectures 3.4 and 3.7. Both are true.

For positive letters, `C v s t` is the sequence `C_{m,n}(s, t)` of Definition 2.2 (`m = v true`, `n = v false`): its `k`-th term is the letter different from the last term of the expansion of `s` by the first `k` terms of `t`. For arbitrary integer letters, `act V k c` is the map `t ↦ C_{m,n}(c, t)` of Definition 3.6 on sequences of length at most `k`, and `vpow i` is `(n, -1)^i`.

```lean
theorem Kolakoski.shen_conjecture_3_4 (n : ℕ) (hn : Even n) (h0 : 0 < n) (j : ℕ) (hj : 0 < j) :
    minimalPeriod (C (fun b => if b then 1 else n) [1]) (List.replicate (2 * j - 1) true) = 2 ^ j

theorem Kolakoski.shen_conjecture_3_7 (n : ℤ) (hn : Even n) (j : ℕ) (hj : 0 < j) :
    minimalPeriod (act (W n) (2 * j - 1) (-1)) (true :: vpow (j - 1)) = 2 ^ j ∧
    minimalPeriod (act (W n) (2 * j - 1) (-1)) (vpow (j - 1) ++ [false]) = 2 ^ j
```

`period_ev` is more general: the first argument can be `m` followed by any palindrome of even length. N. MacAulay (arXiv:2605.14234, Theorem 3) proved before that an orbit of this length exists, but not that it contains the sequence of the conjecture. We found no earlier proof of the conjectures (search on 2026-12-26). `scripts/kolakoski/orbit.py` is a numerical check.

Files (no `native_decide`): `Proofs/KoOrbit.lean`, `Proofs/KoShen.lean`, and `Proofs/Check/KoShen.lean`, which prints the axioms.

### The transformation groups of the Kolakoski sequence (Conjecture 1 of MacAulay)

Source: N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234, Conjecture 1 and Section 3.5.

`K_n` is the group generated by the actions of the letters `p` and `q` in the iterated run-length decoding of sequences of length `n`, and `J_n` is a group defined by a recursion with congruence conditions. MacAulay proved `K_n ≤ J_n` for odd `p + q` and conjectured equality. This is true. The first public proof that we know of is by J. Paglino ([hexagon:2612.09388](https://hexagonmath.org/2612.09388), in the repository [kolakoski-results](https://github.com/paglijoh-code/kolakoski-results) since 2026-12-20). The proof here is different and was found independently. MacAulay also wrote that the limit group `J_∞` is likely to be the inverse limit of the `J_n` and that it seems to be a weakly regular branch group. Both are true.

```lean
theorem KolGroup.macaulay_conjecture : EqualSubgroupsConjecture

theorem KolGroup.card_KGroup (h : Odd (p + q)) (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (KGroup p q n) = 2 ^ jGroupExp n

theorem KolGroup.mem_JInfty_iff (h : Odd (p + q)) (g : TreeAutOp) :
    g ∈ JInftySubgroup p q ↔ ∀ n, truncOpHom n g ∈ JGroup p q h n

theorem KolGroup.JInfty_weakly_regular_branch (h : Odd (p + q)) :
    TreeAut.IsWeaklyRegularBranch (JInftySubgroup p q).unop
```

The definitions, the statement `EqualSubgroupsConjecture`, and the proofs of the theorems of MacAulay come from [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) (Google DeepMind, Apache-2.0), where the conjecture is proved for `n ≤ 3`. They are not copied here. The directory `kolakoski-group` is a separate Lake project with this dependency. An earlier version of this section said that we found no earlier proof. This was wrong. The note describes the earlier work of Paglino, including results on the limit group for `{p, q} = {1, 2}`.

Files (no `native_decide`): `kolakoski-group/Proofs/KgAlg.lean`, `KgMain.lean`, `KgLimit.lean`, and `Check/KgLimit.lean`, which prints the axioms.

### Fertility sets of consecutive-pattern stack-sorting maps (Conjecture 4.1 of Kemeklis)

Source: J. Kemeklis, *Fertility Numbers of Consecutive S_3 Pattern-Avoiding Stack-Sorting Maps*, arXiv:2408.05378v2, Conjecture 4.1.

For `σ ∈ {213, 231}`, the map `SC_σ` sorts permutations using a stack whose top three entries avoid the consecutive pattern `σ`, and the fertility of `π ∈ S_n` is `|SC_σ⁻¹(π)|`. Kemeklis checked `n ≤ 8` and conjectured that `{1, ..., 2^(n-3)}` is contained in the fertility set on `S_n` for all `n ≥ 3`. This is **false** for every `n ≥ 9` and holds if and only if `n ≤ 8`. At `n = 9`, the value `55` is missing (previously reported via exhaustive Python enumeration in [Aurantium-47/fixed-length-fertility-counterexample](https://github.com/Aurantium-47/fixed-length-fertility-counterexample), 2026-10-14). For every `n ≥ 10`, `2^(n-3) - 5` is the largest integer at most `2^(n-3)` that is not a fertility, while `2^(n-3) - d` is achieved for `0 ≤ d ≤ 4`. Also, for all `n ≥ 3`, every fertility is either at most `2^(n-3)` or equal to `2^(n-2)`.

```lean
theorem Km.interval_iff {n : ℕ} (hn : 3 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats) :
    (∀ f : ℕ, 1 ≤ f → f ≤ 2 ^ (n - 3) →
      ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f) ↔ n ≤ 8

theorem Km.isGreatest_missing {n : ℕ} (hn : 10 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats) :
    IsGreatest {f : ℕ | f ≤ 2 ^ (n - 3) ∧
      ¬ ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f} (2 ^ (n - 3) - 5)

theorem Km.fertility_le_or_eq {n : ℕ} (hn : 3 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats)
    (π : Equiv.Perm (Fin n)) :
    π.consecutiveFertility {σ} ≤ 2 ^ (n - 3) ∨ π.consecutiveFertility {σ} = 2 ^ (n - 2)

theorem Km.not_kemeklisFertilityConjecture : ¬ PatternPerm.KemeklisFertilityConjecture
```

The definitions (`Equiv.Perm.consecutiveFertility`, `PatternPerm.KemeklisFertilityConjecture`, `PatternPerm.perm213`, `PatternPerm.perm231`) come from [formal-papers](https://github.com/google-deepmind/formal-papers) (`PaperLib`, Google DeepMind, Apache-2.0) and are not copied here. The directory `kemeklis-fertility` is a separate Lake project with this dependency. We found no earlier proof for `n ≥ 10`, no earlier proof of the `n ≤ 8` threshold, and no earlier formalization (search on 2026-12-27).

Files (no `native_decide`): `kemeklis-fertility/Proofs/KmDefs.lean`, `KmMachine.lean`, `KmBridge.lean`, `KmShape.lean`, `KmBase.lean`, `KmListTen.lean`, `KmListNine.lean`, `KmGap.lean`, `KmMain.lean`, and `Check/KmMain.lean`, which prints the axioms.

### Affine orbits of quadratic functions and 3-designs (Conjecture 1 of Liu and Ding)

Source: H. Liu and C. Ding, *Infinite families of 2-designs from GA_1(q) actions*, arXiv:1707.02003, Conjecture 1.

Let `q = 2^m` with `m ≥ 3`. Liu and Ding conjectured that the images of `{u ∈ GF(q) : Tr(u^3 - u) = 1}` under the maps `x ↦ a x + b` (`a ≠ 0`) form a 3-design if `4 ∤ m`. This is **true**, and the condition is also necessary. More generally, for `q ≥ 16` we decide when the affine orbit of the support of a quadratic function `f` on `GF(q)` is a 3-design: this holds if and only if `f` does not vanish on the radical of its polar form `β`, or the radical has exactly two elements and `∑_{a ≠ 0} (-1)^β(a, l a) = -1` for all `l ≠ 0, 1`. For the Gold functions `Tr(u^(2^h + 1) + c u)` with `gcd(h, m) = 1` and `m ≥ 4`, the orbit is a 3-design if and only if `m` is odd or `Tr(c r) = 1` for some `r ∈ GF(4)`.

```lean
theorem LiuDing.liu_ding_iff {m : ℕ} (hq : Fintype.card F = 2 ^ m) (h3 : 3 ≤ m) :
    IsThreeDesign (affineOrbit (liuDingBlock F)) ↔ ¬ 4 ∣ m

theorem LiuDing.gold_isThreeDesign_iff {m h : ℕ} (hq : Fintype.card F = 2 ^ m) (h4 : 4 ≤ m)
    (hm : Nat.Coprime h m) (c : F) :
    IsThreeDesign (affineOrbit ({u | Algebra.trace (ZMod 2) F (u ^ (2 ^ h + 1) + c * u) = 1} :
      Finset F)) ↔ Odd m ∨ ∃ r : F, r ^ 4 = r ∧ Algebra.trace (ZMod 2) F (c * r) = 1

theorem LiuDing.isThreeDesign_iff [CharP F 2] (hq : 16 ≤ Fintype.card F) (hf : IsQuad f) :
    IsThreeDesign (affineOrbit (supp f)) ↔
      (∃ r ∈ radical f, f r = 1) ∨
        (#(radical f) = 2 ∧ ∀ l, l ≠ 0 → l ≠ 1 → twist f l = -1)
```

We found no earlier proof and no earlier formalization (search on 2026-12-27).

Files (no `native_decide`): `Proofs/LdCore.lean`, `Proofs/LdGold.lean`, and `Proofs/Check/LiuDing.lean`, which prints the axioms.

### Stack-sorting for set partitions: two conjectures of Ganesh, Xia and Ying

Source: S. Ganesh, L. Xia and B. Ying, *More results on stack-sorting for set partitions*, arXiv:2408.05377v1, Section 6.

Conjecture 6.1 says that the maximum number of preimages of a set partition of length `n` under the consecutive `aba`-avoiding stack-sorting map is given by the coefficients of `2x / (1 - 2x + √(1 - 4x³))`. Conjecture 6.2 says that, at length `n(n+1)/2`, the set partition `a_1 a_2² ⋯ a_nⁿ` has the most preimages under the classical `aba`-avoiding map. Both are **false**. The coefficient of `x^(n+1)` is an upper bound for the maximum in Conjecture 6.1 for every `n ≥ 1`, and it is attained if and only if `n ≤ 11`. In Conjecture 6.2, for every `n ≥ 5` the word `1 2² 3² 4³ 5³ 6⁴ 7⁶ 8⁷ ⋯` has more preimages than `1 2² 3³ ⋯ nⁿ`; the values at length 15 are 13838 and 13068.

```lean
theorem Sock.consAba_main {S F : PowerSeries ℚ} (h0 : PowerSeries.constantCoeff S = 1)
    (h2 : S ^ 2 = 1 - 4 * PowerSeries.X ^ 3)
    (hF : (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X) {n : ℕ} (hn : 1 ≤ n) :
    (maxPreimages (stdMap phiConsAba) n : ℚ) ≤ PowerSeries.coeff (n + 1) F ∧
      ((maxPreimages (stdMap phiConsAba) n : ℚ) = PowerSeries.coeff (n + 1) F ↔ n ≤ 11)

theorem Sock.not_consAba_conjecture : ¬ MaxPreimagesConsAbaGFConjecture

theorem SockA.staircase_lt_max {n : ℕ} (hn : 5 ≤ n) :
    (preimageFinset (stdMap phiAba) (staircaseSeq n)).card <
      maxPreimages (stdMap phiAba) (n * (n + 1) / 2)

theorem SockA.not_staircase_conjecture : ¬ MaxPreimagesAbaStaircaseConjecture
```

The definitions and the statements `MaxPreimagesConsAbaGFConjecture` and `MaxPreimagesAbaStaircaseConjecture` come from [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) (Google DeepMind, Apache-2.0), where they are listed as open. The first lemmas of `Proofs/SkAba.lean` are adapted from private lemmas of that repository. The directory `stack-sorting-socks` is a separate Lake project with this dependency. We found no earlier solution (search on 2026-12-27).

Files (no `native_decide`): `stack-sorting-socks/Proofs/SkNum.lean`, `SkGF.lean`, `SkCons.lean`, `SkAba.lean`, `SkMain.lean`, and `Check/SkCheck.lean`, which prints the axioms.

### Independent and multiple hyperplanes of paving matroids (Problems 1 and 2 of Chidiac and Hochstättler)

Source: L. Chidiac and W. Hochstättler, *Independent hyperplanes in oriented paving matroids*, arXiv:2101.12290v1, Section 4.

A hyperplane `H` is simple if `H \ {e}` is a flat for some `e ∈ H`, and multiple otherwise. Problem 1 asks for sparse paving matroids of rank 4 with only a subcubic number of independent hyperplanes. Problem 2 asks whether every paving matroid of rank `r ≥ 4` has `r - 2` points that belong to at least as many simple as multiple hyperplanes. The answers are **yes** and **no**. For `r ≥ 3` and `n ≥ 3 r²` there is a sparse paving matroid of rank `r` on `n` elements, representable over the reals, with at most `C(n-1, r-2)` independent hyperplanes, in which every point belongs to more multiple than simple hyperplanes.

```lean
theorem CH.main {r n : ℕ} (hr : 3 ≤ r) (hn : 3 * r ^ 2 ≤ n) :
    ∃ M : Matroid (Fin n), M.E = Set.univ ∧ M.IsRepresentableOver ℝ ∧ M.IsOrientable ∧
      M.IsSparsePaving ∧ M.rank = r ∧
      {H : Set (Fin n) | IsIndepHyperplane M H}.ncard ≤ (n - 1).choose (r - 2) ∧
      ∀ a, {H : Set (Fin n) | IsSimpleHyperplane M H ∧ a ∈ H}.ncard <
        {H : Set (Fin n) | IsMultipleHyperplane M H ∧ a ∈ H}.ncard

theorem CH.problem_one : ProblemOneSubcubicRankFourSparsePaving

theorem CH.not_problem_two.{u} : ¬ ProblemTwoSimpleVsMultiplePoints.{u}
```

The dependent `r`-subsets of the matroid are the `r`-subsets of `ℤ/n` with a fixed sum. Point sets of this kind occur in the work of Ball and of Lin and Swanepoel on ordinary hyperplanes, so a positive answer to Problem 1 is implicit there. The definitions and the statements of the two problems come from [formal-papers-2021](https://github.com/google-deepmind/formal-papers-2021) (Google DeepMind, Apache-2.0), where the problems are listed as open. The directory `paving-hyperplanes` is a separate Lake project with this dependency. We found no earlier answer to Problem 2 (search on 2026-12-27).

Files (no `native_decide`): `paving-hyperplanes/Proofs/ChCount.lean`, `ChRep.lean`, `ChMat.lean`, `ChMain.lean`, and `Check/ChCheck.lean`, which prints the axioms.

### Iterative graph normalization (Conjecture 1.2 of Guigues)

Source: L. Guigues, *Concerning iterative graph normalization and maximum weight independent sets*, arXiv:2012.07764v1.

One step of the iteration divides every vertex weight by the sum of the weights in the closed neighbourhood and then applies an activation function `h : [0,1] → [0,1]` with `h 0 = 0` and `h 1 = 1` that is strictly convex, or strictly convex on `[0,1/2]` and strictly concave on `[1/2,1]` with `h (1/2) = 1/2`. Conjecture 1.2 says that for every graph with pairwise distinct weights the iteration with a suitable activation function converges to a maximal independent set. For continuous activation functions this is **false**: for every such `h`, all pairwise distinct positive weights lead to maximal independent sets if and only if the graph is a disjoint union of complete graphs. In particular it fails for the path with three vertices and every continuous `h`.

```lean
theorem Ign.main (G : SimpleGraph V) (hh : IsActivationFun h) (hcont : ContinuousOn h (Set.Icc 0 1)) :
    (∀ w : V → ℝ, (∀ i, 0 < w i) → Function.Injective w → ∃ S : Set V,
      Maximal G.IsIndepSet S ∧
        Tendsto (fun k => actGraphNormIter G h k w) atTop (𝓝 (indVec S))) ↔
    ∀ a b c, G.Adj b a → G.Adj b c → a ≠ c → G.Adj a c

theorem Ign.path3 : ¬ ∃ h : ℝ → ℝ, IsActivationFun h ∧ ContinuousOn h (Set.Icc 0 1) ∧
    ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → Function.Injective w → ∃ S : Set (Fin 3),
      Maximal (SimpleGraph.pathGraph 3).IsIndepSet S ∧
        Tendsto (fun k => actGraphNormIter (SimpleGraph.pathGraph 3) h k w) atTop (𝓝 (indVec S))
```

The paper does not say explicitly that activation functions are continuous, and the formal statement `conjConvergenceToMIS` does not require it. Discontinuous functions are not covered here. The definitions and the convergence theorem for complete graphs (`complete_graph_convergence`) come from [formal-papers-2020](https://github.com/google-deepmind/formal-papers-2020) (Google DeepMind, Apache-2.0), where the conjecture is listed as open. The directory `graph-normalization` is a separate Lake project with this dependency. We found no earlier solution (search on 2026-12-27).

Files (no `native_decide`): `graph-normalization/Proofs/IgnTrap.lean`, `IgnMain.lean`, and `Check/IgnCheck.lean`, which prints the axioms.

## Monotonicity of the norm of weighted cut functions (Bérczi, Gehér, Imolay, Lovász, Schwarcz)

For a graph with nonnegative edge weights `w`, the cut function `d_w` is a sum `φ₁ + φ₂` of an increasing and a decreasing submodular function that vanish on the empty set. Let `‖d_w‖₊` be the minimum of `φ₁(V)`. The first open problem in Section 8 of [Monotonic decompositions of submodular set functions](https://arxiv.org/abs/2406.04728) (SIAM J. Discrete Math. 40 (2026)) asks whether `w' ≤ w` implies `‖d_{w'}‖₊ ≤ ‖d_w‖₊`. The answer is no: there are weights in `{0, 1, 2}` on seven vertices with norm `19` such that the norm becomes `77/4` when an edge of weight `1` is deleted.

```lean
theorem CutMono.exists_not_monotone (V : Type*) [Fintype V] [DecidableEq V] (hV : 7 ≤ Fintype.card V) :
    ∃ w w' : Sym2 V → ℝ, (∀ e, 0 ≤ w' e ∧ w' e ≤ w e) ∧
      sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) w) = 19 ∧
      sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) w') = 77 / 4

theorem CutMono.not_monotonicityConjecture : ¬ CutSumDecompMonotonicityConjecture
```

The definitions and the statement `CutSumDecompMonotonicityConjecture` come from [formal-papers](https://github.com/google-deepmind/formal-papers) and [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) (Google DeepMind, Apache-2.0). The directory `cut-norm-monotonicity` is a separate Lake project with this dependency. For graphs without `K₅` monotonicity was proved by Wang, Wang and Yue ([arXiv:2610.40032](https://arxiv.org/abs/2610.40032)). We found no earlier solution for general graphs (search on 2026-12-27).

Files (no `native_decide`; the finite tables are checked with `decide +kernel`): `cut-norm-monotonicity/Proofs/CutTab.lean`, `CutMono.lean`, and `Check/CutCheck.lean`, which prints the axioms. `scripts/check_note.py` checks the tables and the linear combination printed in the note in exact rational arithmetic.

## Orthogonality graphs of binary subspaces in odd dimension (Problem 4.4 of Nikandish)

Source: R. Nikandish, [Annihilating-ideal graphs and orthogonality graphs over F_2](https://arxiv.org/abs/2609.22769), arXiv:2609.22769v2, Problem 4.4.

Two distinct nonzero subspaces of `F_2^n` are adjacent if they are orthogonal for the standard dot product. Adding one vertex adjacent to all others gives the annihilating-ideal graph of a local ring `R_n` of order `2^(n+2)`. Problem 4.4 asks whether the chromatic number exceeds the clique number for infinitely many `n`. **Yes**: this holds for every odd `n ≥ 5`, and for `n = 2k + 1` the difference is at least `2^k / 3`.

```lean
theorem Orth.chromatic_gap (k : ℕ) (hk : 2 ≤ k) :
    (nonzeroSubspaceOrthogGraph (2 * k + 1)).cliqueNum = N k + 1 ∧
      ∀ c : ℕ, (nonzeroSubspaceOrthogGraph (2 * k + 1)).Colorable c →
        ((N k + 1 : ℕ) : ℚ) + 2 ^ k / 3 ≤ c

theorem Orth.not_weaklyPerfect {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    ¬ IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing n))

theorem Orth.infinite_not_weaklyPerfect :
    {n : ℕ | ((annihilatingIdealGraph (NikandishRing n)).cliqueNum : ℕ∞) <
      (annihilatingIdealGraph (NikandishRing n)).chromaticNumber}.Infinite
```

`N k` is the number of nonzero subspaces of `F_2^k`. The graphs, the rings, and the relation between them come from [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) (Google DeepMind, Apache-2.0). The directory `subspace-orthogonality-coloring` is a separate Lake project with this dependency. The clique number for all `n` and the case `n = 6`, where both numbers are 15, are due to Ma, Nikandish and Zhang ([doi:10.5281/zenodo.23210092](https://doi.org/10.5281/zenodo.23210092)). Even `n ≥ 8` is open. We found no earlier solution (search on 2026-12-27).

**How the proof works.** Let `M` be a `k`-dimensional totally isotropic subspace. Its nonzero subspaces have `N k` different colors, and none of these is the color of a line spanned by `1 + m` with `m ∈ M`. Two such lines with `m · m' = 1` are adjacent, so each color class of `m ↦ 1 + m` is a set of pairwise orthogonal vectors. Counting the subspaces `M` through one and through two vectors, and the Cauchy-Schwarz inequality, show that on average more than `1 + 2^k / 3` colors occur on the lines of `M`.

Files (no `native_decide`): `subspace-orthogonality-coloring/Proofs/OrCount.lean`, `OrMain.lean`, and `Check/OrCheck.lean`, which prints the axioms. `scripts/check_note.py` checks the counting lemma for `k ≤ 3` and prints the bounds.

## Linear complementary equi-dual codes (Conjecture 1 of Nikseresht, Namazi and Beygi Khormaei)

Source: A. Nikseresht, S. Namazi, M. Beygi Khormaei, [Linear complementary equi-dual codes](https://arxiv.org/abs/2408.05509), arXiv:2408.05509v1, Conjecture 1.

A code `C ⊆ F^n` is LCED if some coordinate permutation of its dual is a complement of `C`. The conjecture says that `C` is LCED unless the all-ones vector lies in `C ∩ C^⊥`. This is **true** over every field. Moreover, the least number of coordinate transpositions that turn `C^⊥` into a complement of an LCED code `C` is `dim (C ∩ C^⊥)`.

```lean
theorem Lced.conjectureLCED : ConjectureLCED

theorem Lced.isLCED_iff [Nonempty ι] (C : LinearCode F ι) :
    IsLCED C ↔ allOnes F ι ∉ C ⊓ C.euclideanDual

theorem Lced.isLeast_hull [DecidableEq ι] [Nonempty ι] {C : LinearCode F ι} (hC : IsLCED C) :
    IsLeast {m | ∃ l : List (Equiv.Perm ι), (∀ τ ∈ l, τ.IsSwap) ∧ l.length = m ∧
      IsLCP C (pm l.prod C.euclideanDual)}
      (finrank F (C ⊓ C.euclideanDual : Submodule F (ι → F)))
```

`Lced.exists_isCompl_iff` and `Lced.isLeast_swaps` are the same statements for two arbitrary codes with complementary dimensions. The definitions and the statement `ConjectureLCED` come from [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) (Google DeepMind, Apache-2.0). The directory `lced-codes` is a separate Lake project with this dependency. Conjecture 2 of the same paper was proved before in [PrincipiaMathOrg/math-solutions](https://github.com/PrincipiaMathOrg/math-solutions) (MathDB 364319), also with transpositions; that manuscript does not treat Conjecture 1. We found no earlier proof of Conjecture 1 (search on 2026-12-27).

**How the proof works.** Let `x ∈ C ∩ D` and `z ∈ (C + D)^⊥`, and let `τ = (i j)` with `x i ≠ x j` and `z i ≠ z j`. For `u ∈ C ∩ τD` the equation `z · τu = 0` gives `u i = u j`, so `u ∈ D`, and `x` is lost. Hence `dim (C ∩ τD) = dim (C ∩ D) - 1`. Such a pair `i, j` exists if `x` and `z` are not constant.

Files (no `native_decide`): `lced-codes/Proofs/LcCore.lean`, `LcMain.lean`, and `Check/LcCheck.lean`, which prints the axioms. `scripts/check_note.py` checks the general theorem for all pairs of codes with `n ≤ 5` over `F_2` and `n ≤ 4` over `F_3`.

## Double negation degrees of bounded BCK-algebras (Conjecture 4.8 of Evans)

Source: C. M. Evans, *Satisfiability degrees for BCK-algebras*, Sci. Math. Jpn. 87 (2025), no. 1, 63-81, arXiv:2209.13704, Conjecture 4.8.

The double negation degree of a finite bounded BCK-algebra is the proportion of elements `x` with `¬¬x = x`. For an algebra of order `n` it is one of the numbers `k/n` with `2 ≤ k ≤ n`. Evans conjectured that all of them occur, and hence every rational number in `(0, 1]`. This is true, by one explicit family of algebras.

```lean
theorem BckDouble.exists_degree_eq (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ B : BoundedBCK (Fin n), B.degree = (k : ℚ) / n

theorem BckDouble.exists_degree_eq_rat (q : ℚ) (h0 : 0 < q) (h1 : q ≤ 1) :
    ∃ (n : ℕ) (B : BoundedBCK (Fin n)), B.degree = q
```

The conjecture is stated as an open `Prop` in [formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022) (Google DeepMind). Evans proved the analogous conjecture for the commuting degree in arXiv:2504.17283. We found no earlier proof for the double negation degree (search on 2026-12-28).

Files (no `native_decide`): `Proofs/BckDouble.lean` and `Proofs/Check/BckDouble.lean`, which prints the axioms.

## Chermak-Delgado ratios `1/(qp^2)` and `1/(qp^3)` (open problem of Tărnăuceanu)

Source: M. Tărnăuceanu, *On a function related to the Chermak-Delgado measure of a finite group*, arXiv:2607.19588, Open problem: for which `d` is there a finite group `G` with `m(G)/|G|^2 = 1/d`, where `m(G)` is the maximum of `|H| |C_G(H)|`?

The paper shows that every `d` with all prime exponents at least 2 occurs, and that no squarefree `d > 1` occurs. Here is the answer for the two smallest mixed patterns, with primes `p ≠ q`.

```lean
theorem CdRatio.realizable_sq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Realizable (q * p ^ 2) ↔ q ∣ p ^ 2 - 1

theorem CdRatio.realizable_cube (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Realizable (q * p ^ 3) ↔ q = 2 ∨ q = 3 ∧ (p = 2 ∨ p % 3 = 1)
```

The general problem stays open. The definition of the ratio, the theorem on squarefree `d`, and the measure of `S_4` come from [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) (Google DeepMind, Apache-2.0). The directory `chermak-delgado-ratio` is a separate Lake project with this dependency. We found no earlier solution of these cases (search on 2026-12-28).

**How the proof works.** The ratio forces `|G/Z(G)| = d`, and every subgroup of `G/Z(G)` with abelian preimage has order at most `√d`. For `d = qp^3` a Sylow subgroup `N` of order `p^3` of `G/Z(G)` is normal, and the commutator of lifts is an alternating form on `N`. It forces an element of order `q` to act on `N` as a scalar `±1`, or as a cube root of unity on `N/Z(N)`. The groups that realize the values are semidirect products with explicit coordinates.

Files (no `native_decide`): `chermak-delgado-ratio/Proofs/CdPair.lean`, `CdSyl.lean`, `CdPlane.lean`, `CdBig.lean`, `CdSmall.lean`, `CdTwist.lean` (necessity), `CdModel.lean`, `CdCubic.lean`, `CdRed.lean` (groups and reduction), `CdMain.lean`, and `Check/CdMain.lean`, which prints the axioms.

## The rank of a non-singular bicomplex matrix (Problem 1 of Amita, Prakash, Wagh, Kumar and Anjali)

Source: Amita, A. Prakash, M. A. Wagh, S. Kumar, Anjali, *On the Rank of a Bicomplex Matrix*, arXiv:2412.05682, Problem 1.

The rank `ρ(A)` of the paper is the length of the longest chain of non-singular submatrices of orders 1, 2, 3, ..., each contained in the next. The paper proves `ρ(A) = n` for non-singular `n × n` matrices without entries in the set `O₂` of singular numbers if `n ≤ 3`, and asks if this holds for all `n`. It fails for every `n ≥ 4`, and the rank does not even grow with `n`.

```lean
theorem BicoRank.exists_rho_le (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) C2,
      IsUnit A.det ∧ (∀ i j, IsUnit (A i j)) ∧ rho A ≤ n - 2

theorem BicoRank.exists_rho_le_three (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) C2,
      IsUnit A.det ∧ (∀ i j, IsUnit (A i j)) ∧ rho A ≤ 3
```

Here `C2 = ℂ × ℂ` through the idempotent components, and a number is outside `O₂` if it is a unit. The problem is recorded as open in [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) (Google DeepMind). We found no earlier answer (search on 2026-12-28).

**How the proof works.** Let `S` be the matrix of the `n`-cycle, `X = I + 2S`, and `s = ⌊n/2⌋`. The components of `A` are `X⁻¹` and `(X S^s)⁻¹`. In a submatrix of `X⁻¹`, two rows that are not separated by columns in the cyclic order are proportional. If a non-singular submatrix of order 4 contained one of order 3, this would give two disjoint chords `{c, c+s}` and `{e, e+s}` of the cycle, but such chords always cross.

Files (no `native_decide`): `Proofs/BicoRank.lean`, `Proofs/BicoRankThree.lean`, and `Proofs/Check/BicoRankThree.lean`, which prints the axioms.

## The number of minimal prolific compositions (Conjecture 1 of Albert and Tannock)

Source: M. Albert, M. Tannock, *Prolific Compositions*, Discrete Math. Theor. Comput. Sci. 21:2 (2019), article 10, arXiv:1904.05533, Conjecture 1.

A composition `v` is `u`-prolific if every proper extension of `v` contains more occurrences of `u` than `v` does. Albert and Tannock conjectured that for every `r` some `u` has exactly `r` minimal `u`-prolific compositions, and checked by computer that `1 2 2 1^k 2 2 1` has `k + 1` of them for `k ≤ 8`. This holds for every `k`.

```lean
lemma Prol.card_minProlific_familyM {k : ℕ} (hk : 1 ≤ k) :
    (minProlific (familyM k)).card = k + 1

theorem Prol.albertTannock : AlbertTannockProlificConjecture
```

The definitions, the automaton, the cases `k ≤ 8`, and the statement `AlbertTannockProlificConjecture` come from [formal-papers-2019](https://github.com/google-deepmind/formal-papers-2019) (Google DeepMind, Apache-2.0). The directory `prolific-compositions` is a separate Lake project with this dependency. This classification (and with it Conjecture 1) was previously proved in M. Tannock, *Prolific Structures in Combinatorial Classes*, PhD thesis, University of Otago, 2020, Chapter 4, Section 4.3, Proposition 4.41 (pp. 56–58), https://hdl.handle.net/10523/10463. Our note gives an independent proof directly from the Albert–Tannock automaton together with a Lean 4 formalization closing `AlbertTannockProlificConjecture`.

**How the proof works.** The automaton of the paper gives a criterion for prolificity in terms of the positions of the parts that are at least 2. A short lemma on gaps between integers then shows that every prolific composition contains one of `k + 1` explicit compositions. These are prolific, and none contains another.

Files (no `native_decide`): `prolific-compositions/Proofs/PrComb.lean`, `PrDefs.lean`, `PrCrit.lean`, `PrMain.lean`, and `Check/PrMain.lean`, which prints the axioms.

## Multilinear identities of mutations of perm algebras (conjecture of Kaygorodov and Mashurov)

Source: I. Kaygorodov, F. Mashurov, *Mutations of perm algebras*, Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat. 118 (2024), 166, arXiv:2410.10823, Section 5.

A perm algebra is an associative algebra with `abc = bac`. Its `(p,q)`-mutation has the product `⟨a,b⟩ = (ap)b - (bq)a`. The authors conjectured that over a field of characteristic zero all multilinear identities of these mutations follow from six identities of degrees three and four. This is true, and four of the six are enough, over every field in which 6 is invertible.

```lean
theorem PermMut.permMutationIdentitiesConjecture : PermMutationIdentitiesConjecture

theorem PermMut.finrank_multilinearQuotient (K : Type*) [Field K] [NeZero (6 : K)] {n : ℕ} (hn : 2 < n) :
    Module.finrank K (multilinearQuotientPermIdentities K n) = n + (n - 1) ^ 2
```

`PermMut.mem_fourIdeal` is the statement with four identities: `f`, `WA` and the two identities of degree four that are new in the paper. The definitions, the statement of the conjecture, the dimension of the free special algebra and the lower bound come from [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) (Google DeepMind, Apache-2.0); `PmEval.lean` repeats an argument of its file `OpenQuestion.lean` as separate statements. The directory `perm-mutations` is a separate Lake project with this dependency. We found no earlier proof (search on 2026-12-28).

**How the proof works.** Consider the ideal generated by the commutators `a(bc) - b(ac)`, `a(cb) - (ac)b` and `(cb)a - (ca)b`. Twenty-one consequences of the identities in degrees three and four, found by computer and checked by the kernel, imply that all left and right multiplications commute on this ideal. So its multilinear part is spanned by `n(n-1)` explicit elements, and modulo the ideal all words with the same letters are equal. This gives the upper bound `n(n-1) + 1 = n + (n-1)^2`, which is the known lower bound.

Files (no `native_decide`): `perm-mutations/Proofs/PmIdent.lean`, `PmIdentLR.lean`, `PmIdentRR.lean` (identities), `PmComm.lean`, `PmSpan.lean`, `PmEval.lean`, `PmMain.lean`, and `Check/PmMain.lean`, which prints the axioms. Build the modules one at a time if memory is short.

## Shelf polynomials of connected idempotent shelves (Conjecture in Section 5 of Elhamdadi, Fernando and Goonewardena)

Source: M. Elhamdadi, N. Fernando, M. Goonewardena, *Classification of Connected Shelves*, New Zealand J. Math. 56 (2025), 53-68, arXiv:2301.12286, Section 5.

A shelf is a set with `(x*y)*z = (x*z)*(y*z)`. Let `r(x)` be the number of `y` with `x*y = x`, let `c(x)` be the number of `y` with `y*x = y`, and let `P(S)` be the sum of `t^r(x) s^c(x)`. The authors conjectured that `P(S) = |S| s t` for every connected idempotent shelf. This is false. The six transpositions of `S_4` under conjugation, a known connected quandle, have `P = 6 s^2 t^2`. For every `n >= 6` with `n != 7` there is also a counterexample of order `n` that is not a rack.

- `ShelfPoly.counterexamples_ge6_ne7`: a counterexample of every order `n >= 6`, `n != 7`, with exact polynomials in `wedgeE_fin_poly` and `wedgeS9_fin_poly`.
- `ShelfPoly.conjectureC2_false`: the conjecture is false. `rack_counterexample`: it fails for a quandle of order 6.
- `ShelfPoly.lemma14`: the conjecture holds if every row is injective. `lemma15_const`: `r` and `c` are constant for connected quandles. `r_powOpE`: `r` is unbounded.

There is no counterexample of order 7. This is a SAT computation (two encodings, CaDiCaL and Glucose, no proof certificate) and is not formalized. We found no earlier disproof (search on 2026-12-28).

Files (no `native_decide`): `Proofs/ShelfPoly.lean` and `Proofs/Check/ShelfPoly.lean`, which prints the axioms.

## Permanent of the permanent-adjugate over commutative additively idempotent semirings (Huang and Lian, arXiv:1205.6891)

Source: Y. Huang and H. Lian, *On permanents of matrices over a commutative additively idempotent semiring*, arXiv:1205.6891; Fuzzy Systems and Mathematics (in Chinese) 28(3) (2014), 37-44, after Theorem 3.3 / Remark 3.4.

Let `S` be a commutative additively idempotent semiring (`a + a = a`). For an `n x n` matrix `A`, `adj(A)` has `(i, j)` entry `per A(j|i)` (deleting row `j` and column `i`). Huang and Lian proved `per(adj A) = (per A)^(n-1)` under a diagonal-dominance hypothesis and wrote that the general case is not known. We prove that `per(adj A) = (per A)^(n-1)` holds for every `n >= 1`, every `n x n` matrix `A`, and every commutative additively idempotent semiring `S` (comparing monomials via Konig theorem and bordering).

- `PermAdjMain.permanent_permAdj`: `(permAdj A).permanent = A.permanent ^ N` for `A : Matrix (Fin (N + 1)) (Fin (N + 1)) S` over `IdemCommSemiring S`.
- `PermAdjMain.permAdj_le_pow` and `PermAdjMain.pow_le_permAdj`: the two inclusions (Konig on `expOfTerm`, and bordered matrix `PermAdjBorder.border` plus Konig).
- `PermAdjKoenig.exists_list_permInd_sum`: Konig theorem for nonnegative integer matrices with equal line sums (via Hall marriage theorem).

Files (no `native_decide`): `Proofs/PermAdjMain.lean`, `Proofs/PermAdjKoenig.lean`, `Proofs/PermAdjBorder.lean`, and `Proofs/Check/PermAdjMain.lean`, which prints the axioms.

## Potent plus nilpotent decompositions over finite commutative rings (Conjecture of Danchev, Garcia and Gomez Lozano, arXiv:2102.10460)

Source: P. Danchev, E. Garcia, M. Gomez Lozano, *Decompositions of Matrices into Potent and Square-Zero Matrices*, arXiv:2102.10460v1; Int. J. Algebra Comput. 32(2) (2022), 251-263, closing Conjecture and characteristic-$p^m$ question.

Every square matrix over a finite commutative ring `R` whose Jacobson radical satisfies `Ring.jacobson R ^ m = ⊥` (`m >= 2`) is the sum of a potent matrix (`P ^ k = P` for some `k >= 2`) and a nilpotent matrix `N` with `N ^ m = 0`. Specializing to `R = ZMod (p ^ m)` proves the closing conjecture of Danchev, Garcia and Gomez Lozano (`PotentNilpotentBoundConjecture`). The bound `m` is sharp for every `m >= 2`, `n >= 1`, and prime `p` (`p • 1` cannot be decomposed with nilpotency order `m - 1`), and no uniform bound depends solely on `CharP R (p ^ m)` (counterexample `ZMod (p ^ m)[X] / (X ^ (k + 1))`).

- `PotentNilp.potentNilpotentBoundConjecture`: exact type `Papers.arxiv_2102_10460.PotentNilpotentBoundConjecture` from [formal-papers-2021](https://github.com/google-deepmind/formal-papers-2021) (Google DeepMind, commit `44d59df0aa601f2129f6a1eab8d44caedfddbccc`, `arxiv/2102.10460`).
- `PotentNilp.isPotentAddNilpotentOrderLE_matrix_of_jacobson_pow_eq_bot`: the general theorem for finite commutative rings with `Ring.jacobson R ^ m = ⊥`.
- `PotentNilp.sharpness_potentNilpotentBound`: sharpness at `p • 1` for all `m >= 2`, `n >= 1`, prime `p`.
- `PotentNilp.exists_finite_commRing_charP_prime_pow_not_isPotentAddNilpotentOrderLE`: negative answer to the characteristic-$p^m$ question for every bound `k >= 1`.

Files (no `native_decide`): `potent-nilpotent/Proofs/PotCorner.lean`, `PotMain.lean`, and `Check/PotMain.lean`, which prints the axioms. The directory `potent-nilpotent` is a separate Lake project depending on `formal-papers-2021`.

## Maximal order-index of matrices over noncommutative inclines (Cao--Kim--Roush 1984 / Han--Sin 2015, arXiv:1510.07383)

Source: Z. Q. Cao, K. H. Kim, F. W. Roush, *Incline Algebra and Applications* (Wiley, 1984), Section 5.5, fourth open problem; S. C. Han and G. S. Sin, *Order-indices and order-periods of 3x3 matrices over commutative inclines*, arXiv:1510.07383v1 (2015), Section 5.

Over a noncommutative incline (`IdemSemiring` with `a * b <= a` and `a * b <= b`), the universal matrix power inequality `X ^ r <= X ^ s` holds for all `n x n` matrices iff every length-`r` walk on `Fin n` admits a length-`s` kept subwalk (same endpoints, edge list a subsequence). For every `n >= 2`, there exists `d > 0` such that `X ^ (s + d) <= X ^ s` holds universally for `n x n` matrices over noncommutative inclines if and only if `s >= n * (n - 1)` (contrasting with the commutative threshold `(n - 1) ^ 2 + 1` of Han and Li 2007). In particular, at `n = 3`, `X ^ 11 <= X ^ 5` fails over noncommutative inclines, answering the Cao--Kim--Roush / Han--Sin open problem negatively.

- `Incl.max_order_index`: for `n >= 2` and `s : Nat`, `(∃ d, 0 < d ∧ PowLe n (s + d) s) ↔ n * (n - 1) ≤ s`.
- `Incl.not_powLe_eleven_five`: `¬ PowLe 3 11 5`.
- `Incl.powLe_iff_shortens`: `PowLe n r s ↔ Shortens (Fin n) r s` (via the free noncommutative incline `FreeIncline`).
- `InclUpper.exists_shortens` and `Incl.not_shortens`: upper bound (explicit `M > 0`) and lower-bound counterexample family.

Files (no `native_decide`): `Proofs/InclDefs.lean`, `Proofs/InclAlg.lean`, `Proofs/InclLower.lean`, `Proofs/InclUtil.lean`, `Proofs/InclUpper1.lean`, `Proofs/InclUpper2.lean`, `Proofs/InclUpper.lean`, `Proofs/InclMain.lean`, and `Proofs/Check/InclMain.lean`, which prints the axioms.

## Build

You need Lean `v4.36.0` (see `lean-toolchain`) and Mathlib tag `v4.36.0`. The exact Mathlib commit is pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

We built this from a fresh clone, reusing a prebuilt Mathlib, on Windows 11 x86-64 with one Lean process at a time.
- `lake build` finished with "Build completed successfully (2832 jobs)" before A001110 was added. `Proofs/A001110.lean`, `Proofs/A258748.lean` and `Proofs/A230032.lean` were then built on their own with `lake build Proofs.<name>` (each well under a minute, under 3.3 GB).
- `Proofs/JIS_08_4_1.lean`, `Proofs/JIS_08_4_1_Companion.lean` and `Proofs/JIS_14_3_6.lean` were built with `lake build Proofs.<name>`, each in a few minutes under 3.3 GB.
- `Proofs/JIS_11_6_8.lean` was built with `lake build Proofs.JIS_11_6_8` under 3.3 GB.
- `Proofs/JIS_17_6_3.lean` and `Proofs/JIS_17_6_3_General.lean` were built with `lake build Proofs.JIS_17_6_3_General` under 3.3 GB.
- `Proofs/JIS_14_8_4.lean` was built with `lake build Proofs.JIS_14_8_4` under 1.9 GB.
- `Proofs/JIS_13_9_1.lean` was built with `lake build Proofs.JIS_13_9_1` under 1.9 GB.
- `Proofs/INT_20_A78.lean` and the files in `Proofs/INT_20_A78/` were built one module at a time (`Defs`, `Comb`, `Phi3`, `Phi9`, `Mod2`, then `Proofs.INT_20_A78`), each under 1.9 GB.
- `Proofs/INT_20_A78/Full.lean` and `Proofs/Check/INT_20_A78_Full.lean` were built after them, one module at a time under 5 GB; the check reported "Build completed successfully (3227 jobs)" and `keith_conjecture2_second_iff` depends only on propext, Classical.choice and Quot.sound.
- `Proofs/EJC_28_3_P12.lean`, `EJC_28_3_P12_Main.lean` and `EJC_28_3_P12_General.lean` were built with `lake build Proofs.EJC_28_3_P12_General` under 2.5 GB.
- `Proofs/EJC_28_3_P12_Long*.lean` were built with `lake build Proofs.EJC_28_3_P12_Long` (6395 jobs) under 3.3 GB, after the modules it imports had been built one at a time.
- `Proofs/EJC_28_3_P12_Long_M6a.lean`, `M6b.lean` and `M6c.lean` were built one module at a time in that order with `lake build Proofs.EJC_28_3_P12_Long_M6<a|b|c>` under 3.3 GB, on Windows 11 x86-64 with one Lean process at a time and the Mathlib packages reused from a local build. The builds end with "Build completed successfully" (6379, 6381 and 6383 jobs, and 6385 jobs for `Proofs.Check.EJC_28_3_P12_Long_M6`).
- `Proofs/EJC_28_3_P12_Long_M7a.lean`, `M7b.lean` and `M7.lean` were built one module at a time in that order with `lake build Proofs.EJC_28_3_P12_Long_M7a`, `M7b` and `M7` under 3.3 GB, on Windows 11 x86-64 with one Lean process at a time and the Mathlib packages reused from a local build. The builds end with "Build completed successfully" (6385, 6387 and 6389 jobs, and 6391 jobs for `Proofs.Check.EJC_28_3_P12_Long_M7`).
- `Proofs/EJC_28_3_P12_GenM_*.lean` (11 modules) were built one module at a time in dependency order (`Defs`, `Bridge`, `BpBridge`, `Recur`, `G2Aux`, `G2Aux2`, `Base1`, `G4Aux`, `Base2`, `Chain`, `Main`) with `lake build Proofs.EJC_28_3_P12_GenM_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6391 to 6411 jobs, and 6413 jobs for `Proofs.Check.EJC_28_3_P12_GenM`).
- `Proofs/EJC_28_3_P12_NcA_*.lean` (11 modules) were built one module at a time in dependency order (`Defs`, `Bridge`, `Layers`, `BpBridge`, `Recur`, `Base1`, `F2Aux`, `F2Aux2`, `Base2`, `Chain`, `Main`) with `lake build Proofs.EJC_28_3_P12_NcA_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6391 to 6427 jobs, and 6429 jobs for `Proofs.Check.EJC_28_3_P12_NcA`).
- `Proofs/EJC_28_3_P12_NcI_*.lean` (5 modules) were built one module at a time in dependency order (`Defs`, `Bridge`, `CountAux`, `Count`, `Main`) with `lake build Proofs.EJC_28_3_P12_NcI_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6393 to 6473 jobs, and 6475 jobs for `Proofs.Check.EJC_28_3_P12_NcI`).
- `Proofs/RS_*.lean` (6 modules) were built one module at a time in dependency order (`Defs`, `Occ`, `Coord`, `Odd`, `Step`, `Main`) with `lake build Proofs.RS_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6373 to 6397 jobs, and 6399 jobs for `Proofs.Check.RS`).
- `Proofs/TD_*.lean` (6 modules) were built one module at a time in dependency order (`Defs`, `Occ`, `Coord`, `Coprime`, `Step`, `Main`) with `lake build Proofs.TD_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6373 to 6389 jobs, and 6391 jobs for `Proofs.Check.TD`).
- `Proofs/DD_*.lean` (6 modules) were built one module at a time in dependency order (`Defs`, `Occ`, `Coord`, `Coprime`, `Step`, `Main`) with `lake build Proofs.DD_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6375 to 6401 jobs, and 6403 jobs for `Proofs.Check.DD`).
- `Proofs/DE_*.lean` (6 modules) were built one module at a time in dependency order (`Defs`, `Occ`, `Coord`, `Coprime`, `Step`, `Main`) with `lake build Proofs.DE_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6373 to 6389 jobs, and 6391 jobs for `Proofs.Check.DE`).
- `Proofs/NCTD_*.lean` (20 modules) were built one module at a time in dependency order (`Defs`, `Arith`, `Key`, `Hit`, `Top`, `Sem`, `Suff`, `Necc`, `CardDefs`, `CardAcc`, `CardE`, `CardPred`, `CardSum`, `CardSub`, `CardSupA`, `CardSupB`, `CardSet`, `Card`, `Zero`, `Main`) with `lake build Proofs.NCTD_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6375 to 6427 jobs, and 6429 jobs for `Proofs.Check.NCTD`).
- `Proofs/CM_33_2_P5.lean` was built with `lake build Proofs.CM_33_2_P5` under 3.0 GB.
- `Proofs/CM_33_2_P5_Complement.lean` was built with `lake build Proofs.CM_33_2_P5_Complement` under 3.3 GB.
- `Proofs/CM_33_2_P5_Depth.lean` and `Proofs/CM_33_2_P5_Upper.lean` were built with `lake build Proofs.CM_33_2_P5_Upper` (6379 jobs) under 3.3 GB.
- `Proofs/Keith3Adic.lean` was built with `lake build Proofs.Keith3Adic` (3261 jobs) under 3.3 GB.
- `Proofs/Involve_12_7.lean` was built with `lake build Proofs.Involve_12_7` under 3.3 GB.
- `Proofs/Involve_12_7_Conj44.lean` was built with `lake build Proofs.Involve_12_7_Conj44` under 3.3 GB (2103 jobs, including `Proofs.Involve_12_7`).
- `Proofs/MBonacciClosedC*.lean` (seven modules) were built with `lake build Proofs.MBonacciClosedC` (1095 jobs) under 3.3 GB.
- `Proofs/FibClosedC*.lean` (seven modules, importing the `MBonacciClosedC` modules) were built with `lake build Proofs.FibClosedC` (2025 jobs) under 3.3 GB.
- `Proofs/GroupSC_*.lean` (13 modules, not counting `GroupSC_Joint`) were built one module at a time in dependency order (`Defs`, `Block`, `Quot`, `Upper`, `Lower`, `T1`, `Int`, `Suffix`, `AlignedUp`, `AlignedLow`, `MultQ`, `MultC`, `Iter`) with `lake build Proofs.GroupSC_<name>` under 3.3 GB; `Defs` also builds `Proofs.EJC_28_3_P12_General` (6381 jobs), and `Iter` also builds `Proofs.EJC_28_3_P12_Long_M2` if it is not built yet.
- `Proofs/PermSC_Defs.lean` through `Proofs/PermSC_Bridge.lean` (11 modules) were built one module at a time in dependency order (`Defs`, `Block`, `Quot`, `Nerode`, `Suffix`, `ZUpper`, `ZLower`, `MultQ`, `MultC`, `Iter`, `Bridge`) with `lake build Proofs.PermSC_<name>` under 3.3 GB (about 240 seconds in total for the 11 modules plus `lake build Proofs.Check.PermSC` on Windows 11 x86-64 with one Lean process at a time).
- `Proofs/LU2109_*.lean` (five modules) and `Proofs/PP_*.lean` (seven modules, including `PP_Sanity`) were built one module at a time in dependency order with `lake build Proofs.<name>` under 3.3 GB, on Windows 11 x86-64 with one Lean process at a time and the Mathlib packages reused from a local build. The builds end with "Build completed successfully" (1751 to 3261 jobs for the LU2109 modules, 6387 to 6417 jobs for the PP modules, the larger counts being the already built `EJC_28_3_P12` and `PermSC` dependencies).
- `Proofs/LU55_Kernel.lean`, `LU55_Signs.lean`, `LU55_Blocks.lean`, `LU55_Automaton.lean`, `LU55_Main.lean` and `Proofs/Check/LU55.lean` (Lipka-Ulas Conjecture 5.5) were built in this order, one module at a time, in a clean clone on 2026-12-20 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Each build ends with "Build completed successfully" (2137 jobs for `LU55_Kernel`, 3249 to 3265 jobs for the others), and `#print axioms LU2109.conjecture_5_5` prints `[propext, Classical.choice, Quot.sound]`.
- `Proofs/LU56_Bounds.lean`, `LU56_Main.lean` and `Proofs/Check/LU56.lean` (Lipka-Ulas Conjecture 5.6) were built in this order, one module at a time, in a clean clone on 2026-12-21 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Each build ends with "Build completed successfully" (`3253`, `3319` and `3321` jobs respectively), and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all six theorems in `Proofs/Check/LU56.lean`.
- `Proofs/PPGen_*.lean` (six modules: `Window`, `Layers`, `Count`, `Main`, `Sanity`, `Nec`; `PPGen_NecMul` is listed below) were built one module at a time in that order with `lake build Proofs.PPGen_<name>` under 3.3 GB, on Windows 11 x86-64 with one Lean process at a time and the Mathlib packages reused from a local build. The builds end with "Build completed successfully" (6389 to 6421 jobs, and 6423 jobs for `Proofs.Check.PPGen`).
- `Proofs/PPGenStar_*.lean` (four modules: `Basic`, `Window`, `Layers`, `Main`) were built one module at a time in that order with `lake build Proofs.PPGenStar_<name>` under 3.3 GB, in the same setting. The builds end with "Build completed successfully" (6423 to 6429 jobs, and 6431 jobs for `Proofs.Check.PPGenStar`).
- `Proofs/PPGen_NecMul.lean` and `Proofs/GroupSC_Joint.lean` were built with `lake build Proofs.PPGen_NecMul` and `lake build Proofs.GroupSC_Joint` under 3.3 GB, in the same setting, after the `PPGen_*` and `GroupSC_*` modules they import. The builds end with "Build completed successfully" (6425 and 6405 jobs, and 6427 and 6407 jobs for `Proofs.Check.PPGen_NecMul` and `Proofs.Check.GroupSC_Joint`).
- `Proofs/KW_Problem1.lean` was built with `lake build Proofs.KW_Problem1` under 3.3 GB, in the same setting, in under 10 seconds; `lake build Proofs.Check.KW_Problem1` then ends with "Build completed successfully (2451 jobs)".
- `Proofs/KW_Problem2.lean` and `Proofs/Check/KW_Problem2.lean` were built one at a time in a clean clone on 2026-12-20 under a 5 GB memory cap; the Check build ends with "Build completed successfully (2451 jobs)" and prints `[propext, Quot.sound]` for both `kw_problem2` and `kw2_exp3`.
- `Proofs/KW_Problem6.lean` and `Proofs/Check/KW_Problem6.lean` were built one at a time in a clean clone on 2026-12-20 under a 5 GB memory cap; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `kw_problem6` and the five supporting theorems listed in the check file.
- `Proofs/KP_TwoNuclei.lean` and `Proofs/Check/KP_TwoNuclei.lean` were built one at a time in a clean clone on 2026-12-20 under a 5 GB memory cap; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `kp_problem56`, `kp_problem58` and `kp_problem511`.
- `Proofs/CLoop58Defs.lean`、`CLoop58Loop.lean`、`CLoop58Nuc.lean`、`CLoop_Problem58.lean` 及 `Proofs/Check/CLoop_Problem58.lean` 于 2026-12-20 在干净副本中依次单模块构建，内存硬上限为 5 GB，全部 exit 0。Check 文件列出的八条定理公理均为 `[propext, Classical.choice, Quot.sound]`。
- `Proofs/CLoop58CriterionCore.lean`、`CLoop58CriterionAction.lean`、`CLoop58CriterionLinear.lean`、`CLoop58CriterionBlocks.lean`、`CLoop58CriterionExtension.lean`、`CLoop58Criterion.lean` 及 `Proofs/Check/CLoop58Criterion.lean` 于 2026-12-20 在独立公开副本中按 import 拓扑依次单模块构建（复核时删除 `Check/CLoop58Criterion.olean` 强制重编），内存硬上限为 5 GB，全部 exit 0。Check 文件列出的 criterion、hasCharacter_of_realized、realized_of_hasCharacter 与 F₂² 实例定理公理均为 `[propext, Classical.choice, Quot.sound]`。
- `Proofs/Crazy205_Spec.lean`、`Proofs/Crazy205_Reduce.lean`、`Proofs/Crazy205_Return.lean`、`Proofs/Crazy205_Meets.lean`、`Proofs/Crazy205_Prop.lean`、`Proofs/Crazy_Probe.lean`、`Proofs/Crazy205_Base.lean`、`Proofs/Crazy205_Bridge.lean`、`Proofs/Crazy205_Final.lean`、`Proofs/Crazy_Residual_Spec.lean`、`Proofs/Crazy_Gen.lean`、基点模块 `Proofs/Crazy_K<Unit>_Base*.lean`、`Proofs/Crazy_K211.lean`、`Proofs/Crazy_K217.lean`、`Proofs/Crazy_K221.lean`、`Proofs/Crazy_K225.lean`、`Proofs/Crazy_K229.lean`、`Proofs/Crazy_K237.lean`、`Proofs/Crazy_K241.lean`、`Proofs/Crazy_Residual.lean` 及 `Proofs/Check/Crazy205.lean`、`Proofs/Check/Crazy_Residual.lean` 于 2026-12-20 在干净副本中按 import 拓扑依次单模块构建，内存硬上限为 5 GB，全部 exit 0。Check 文件列出的定理公理均为 `[propext, Classical.choice, Quot.sound]`（基点 `decide` 证书无公理）。
- `Proofs/ZSF_*.lean` (seven modules: `Defs`, `Nbhd`, `Lower`, `Cat`, `StrongBig`, `StrongSmall`, `Main`) were built one module at a time in that order with `lake build Proofs.ZSF_<name>` under 3.3 GB, in the same setting; `lake build Proofs.Check.ZSFlow` then ends with "Build completed successfully (2607 jobs)" and reports that `ZSFlow.mainTheorems` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Leaper_*.lean` (ten modules: `Defs`, `Bridge`, `ListCycle`, `Row1`, `OneTwo`, `DiagEnds`, `Diag2`, `DiagBelow`, `DiagThresh`, `Main`) were built one module at a time in that order with `lake build Proofs.Leaper_<name>` under 3.3 GB, in the same setting; `lake build Proofs.Check.Leaper` then ends with "Build completed successfully (2253 jobs)" and reports that `Leaper.muVar_exceptions` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Leaper_DiagClassify.lean` (1714 lines) was built with `lake build Proofs.Leaper_DiagClassify` in a clean clone on 2026-12-20 under a 5 GB memory cap; `lake build Proofs.Check.Leaper` then reports that `Leaper.diagThresh_classify_genuine` and `Leaper.diagThresh_exactly_two_tours` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Leaper_MuVarUp.lean`, `Proofs/Leaper_MuVarLowRing.lean`, `Proofs/Leaper_MuVarLowUniq.lean` and `Proofs/Leaper_Conj2.lean` were built one module at a time in that order with `lake build Proofs.<name>` under 5 GB, in the same setting, after the ten `Leaper_*` modules above; `lake build Proofs.Check.Leaper` then ends with "Build completed successfully (2573 jobs)" and reports that `Leaper.muVar_exceptions`, `Leaper.muVar_le_conj2`, `Leaper.conj2_unique_below` and `Leaper.muVar_conj2` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/MuDiv_*.lean` (fifteen modules: `Defs`, `UpperSeg`, `Upper`, `LowerCount`, `LowerCert`, `Lower`, `LowerGen`, `UpperA2`, `UpperA3`, `GenSeg`, `GenEven`, `GenOddA`, `GenOddS`, `GenOdd`, `Gen`) were built one module at a time in that order with `lake build Proofs.MuDiv_<name>` under 3.3 GB, in the same setting, after the `Leaper_*` modules they import had been built. The five check files `Proofs/Check/MuDivUpper.lean`, `MuDivEq.lean`, `MuDivGen.lean`, `MuDivGen2.lean` and `MuDivGen3.lean` then build as well; each reported theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Conj3_*.lean` (four modules: `Bk`, `Seg`, `Tour`, `Main`) and `Proofs/Conj3U_*.lean` (seven modules: `Defs`, `Bits`, `Least`, `Good`, `Bad`, `Tail`, `Main`) were built one module at a time in that order with `lake build Proofs.Conj3_<name>` and `lake build Proofs.Conj3U_<name>` under 3.3 GB, on Windows 11 x86-64 with one Lean process at a time and the Mathlib packages reused from a local build. The builds end with "Build completed successfully" (2077 to 2679 jobs). `lake build Proofs.Check.Conj3Exist` (2667 jobs) and `lake build Proofs.Check.Conj3U` (2681 jobs) then end with "Build completed successfully" and report that `Leaper.exists_tour_conj3` and `Leaper.unique_tour_k1` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Conj3UK_*.lean` (27 modules) and `Proofs/Conj3_Unique.lean` were built one module at a time in dependency order with `lake build Proofs.<name>` under 3.3 GB, in the same setting; every build ended with "Build completed successfully", and `lake build Proofs.Check.Conj3_Unique` reports that `Leaper.unique_tour_conj3` and `Leaper.exists_tour_conj3` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Conj3V_*.lean` (seven modules: `Bits`, `Count`, `Class`, `Ghost`, `Unpaired`, `Switch`, `Main`) were built one module at a time in that order with `lake build Proofs.Conj3V_<name>` under 3.3 GB, in the same setting, followed by their check files; `lake build Proofs.Check.Conj3V_Main` ends with "Build completed successfully (2265 jobs)" and reports that `Leaper.tour_count_k1` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Conj3W_*.lean` (sixteen modules: `Defs`, `Cols`, `Model`, `Chain`, `Count`, `Local`, `Edges`, `Graph`, `Cycle`, `Masks`, `Color`, `Join`, `Codec`, `Ghost`, `Glue`, `Main`) were built one module at a time in that order with `lake build Proofs.Conj3W_<name>` under 3.3 GB, in the same setting; `lake build Proofs.Check.Conj3W_Main` then ends with "Build completed successfully (2657 jobs)" and reports that `Leaper.tour_count_a3` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Conj4W_*.lean` (sixteen modules, same names and order as `Conj3W_*`) were built one module at a time in that order with `lake build Proofs.Conj4W_<name>` under 5 GB, in the same setting; `lake build Proofs.Check.Conj4W_Main` then ends with "Build completed successfully (2669 jobs)" and reports that `Leaper.tour_count_a4` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Conj5W_*.lean` (22 modules) were built one module at a time in dependency order (`Defs`, `Cols`, `Model`, `Chain`, `Edges`, `Graph`, `Local`, `Routes`, `ReturnBase`, `Extend`, `ReturnF`, `ReturnT`, `Return`, `Masks`, `Codec`, `Color`, `Count`, `Cycle`, `Ghost`, `Join`, `Glue`, `Main`) with `lake build Proofs.Conj5W_<name>` under 5 GB, in the same setting; `lake build Proofs.Check.Conj5W_Main` then ends with "Build completed successfully (2689 jobs)" and reports that `Leaper.tour_count_a5` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/ConjAW_*.lean` (41 modules) were built one module at a time in dependency order (`Defs`, `Glue`, `LemmaP`, `BLetter`, `Boxes`, `Spec`, `CountWork`, `Flood`, `Count`, `DefsG`, `Cols`, `Model`, `Edges`, `LocalBase`, `BoxesHyp`, `Graph`, `StepHyp`, `Cycle`, `GProof`, `Local`, `RoutesBase`, `PairRule`, `PairLeft`, `PairMirror`, `PairLeftCol`, `PairLeftWalk`, `Pairings`, `Routes`, `ReturnBase`, `Extend`, `ReturnF`, `ReturnT`, `Return`, `Masks`, `Codec`, `Color`, `Ghost`, `Join`, `GlueExt`, `Bijection`, `Main`) with `lake build Proofs.ConjAW_<name>` under 5 GB, in the same setting; `lake build Proofs.Check.ConjAW_Main` then ends with "Build completed successfully (2865 jobs)" and reports that `Leaper.tour_count_general`, `ConjAW.tour_words`, `ConjAW.gA_zero`, `ConjAW.large_r`, `ConjAW.joinW`, `ConjAW.extendW` and `ConjAW.routeExistsW` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/Singmaster_*.lean` were built one module at a time in dependency order (`Core`, `CertL`, `Cert1` to `Cert4`, `EnumGen`, `Enum`, `Sol`, `27744`) with `lake build Proofs.Singmaster_<name>` under 3.3 GB, in the same setting, each in under two minutes; `lake build Proofs.Check.Singmaster` then ends with "Build completed successfully (6393 jobs)".
- `Proofs/A262999/C0` to `C5` took about 3 minutes each and `Main` about 1 minute.
- `Proofs/BGShuffle.lean` was built with `lake build Proofs.BGShuffle` (3 jobs, 9.0s for the module) under 3.3 GB, on Windows 11 x86-64 with one Lean process at a time and the Mathlib packages reused from a local build. The file has no imports and does not import Mathlib; `lake build Proofs.Check.BGShuffle` then ends with "Build completed successfully (5 jobs)".
- `Proofs/KrullPudwell_*.lean` (four modules: `Defs`, `Layered`, `Count`, `Main`) were built one module at a time in that order with `lake build Proofs.KrullPudwell_<name>` under 5 GB, in the same setting; `lake build Proofs.Check.KrullPudwell` then ends with "Build completed successfully (1741 jobs)" and reports that `KrullPudwell.not_layered_optimal_ten` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Proofs/KrullPudwell_Univ*.lean` (five modules: `UnivComp`, `UnivCount`, `UnivScore`, `UnivSwap`, `UnivMain`) and `Proofs/Check/KrullPudwell_Univ.lean` were built one module at a time in that order in a clean clone on 2026-12-21 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Each build ends with "Build completed successfully" (`1743`, `1753`, `1765`, `1767`, `1769`, and `1771` jobs respectively), and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for both `KrullPudwell.not_layered_optimal_all` and `KrullPudwell.exists_better_of_layered`.
- `Proofs/GTMAP.lean` and `Proofs/Check/GTMAP.lean` were built one module at a time in that order in a clean clone on 2026-12-21 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Both builds end with "Build completed successfully" (`1743` jobs for `Check.GTMAP`), and `#print axioms` prints `[propext, Quot.sound]` for `GTMAP.gtmFixed_isFixedPoint` and `GTMAP.isGTMFixedPoint_eq`, and `[propext, Classical.choice, Quot.sound]` for `GTMAP.gtm_ap_lower`, `GTMAP.gtm_ap_upper`, and `GTMAP.gtm_ap_exact`.
- `Proofs/GTMAPAll.lean` and `Proofs/Check/GTMAPAll.lean` were built one module at a time in that order in a clean clone on 2026-12-21 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Both builds end with "Build completed successfully" (`1745` jobs for `Check.GTMAPAll`), and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `GTMAP.gtm_overlap_free`, `GTMAP.gtm_ap_upper_lt`, and `GTMAP.gtm_ap_max_all_diff`.
- `Proofs/SobolewskiConj3_*.lean` (`Base`, `Pack`, `Core`, `Sum`, `Wit`), `Proofs/SobolewskiConj3.lean`, and `Proofs/Check/SobolewskiConj3.lean` were built one module at a time in dependency order in a clean clone on 2026-12-21 under a 3.5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully" (`1839`, `1841`, `1843`, `1997`, `1743`, `2007`, and `2009` jobs respectively), and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `SobolewskiConj3.thueMorse_ap_le_add_five`, `SobolewskiConj3.thueMorse_ap_le_add_four_of_not_even_mersenne`, and `SobolewskiConj3.sobolewski_conjecture_3`.
- `Proofs/FindStat494_*.lean` (`Defs`, `Telescope`, `Peel`, `State`, `Glue`, `Eval`, `EvalData`, `EvalInter`), `Proofs/FindStat494.lean`, and `Proofs/Check/FindStat494.lean` were built one module at a time in dependency order in a clean clone on 2026-12-21 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully" (`3069`, `2483`, `3075`, `3077`, `3079`, `3081`, `3083`, `3085`, `3089`, and `3089` jobs respectively), and `#print axioms` prints `[propext, Quot.sound]` for `FindStat494.compPerm_involutive` and `compPerm_no_fixed_point`, and `[propext, Classical.choice, Quot.sound]` for `altSum_30_mod_31`, `altSum_30_ne_zero`, `refute_csp_30`, `not_csp_complement_30`, and `not_conjecture_6_39`.
- `Proofs/LehmerHomomesy_*.lean` (`WitnessData`, `Defs`, `Orbit`, `Projection`, `Bridge`, `Consecutive3`, `Classical3`, `Vincular3`, `Obstruction4`, `Barred`), `Proofs/LehmerHomomesy.lean`, and `Proofs/Check/LehmerHomomesy.lean` were built one module at a time in dependency order in a clean clone on 2026-12-22 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all 23 restated theorems and the three non-degeneracy witnesses.
- `Proofs/TrapezoidA4_*.lean`, `Proofs/TrapezoidA4.lean`, and `Proofs/Check/TrapezoidA4.lean` were built one module at a time in dependency order in a clean clone on 2026-12-22 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all eleven listed theorems. The eight `RowB` files are memory-heavy; build them one at a time.
- `Proofs/LehmerChar_*.lean`, `Proofs/LehmerChar.lean`, and `Proofs/Check/LehmerChar.lean` were built one module at a time in dependency order in this repository on 2026-12-23 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all seven restated theorems.
- `Proofs/LehmerChar_{PhiD,Parity,Bulk,Slope,BulkPoly,Mask101}.lean`, `Proofs/LehmerEdge_*.lean`, and `Proofs/Check/LehmerEdgeAll.lean` were built one module at a time in dependency order in this repository on 2026-12-24 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `LehmerHomomesy.vincular_single_not_homomesic` and `LehmerHomomesy.vincular_single_not_homomesic_mid`. On the same day the build products of all 90 modules in the import closure of the Check file were deleted on a second machine and rebuilt from the same sources, with the same result.
- `Proofs/LehmerDigitPattern.lean`, `Proofs/LehmerLin4*.lean`, `Proofs/LehmerProduct*.lean`, and `Proofs/Check/LehmerLin4.lean` were built one module at a time in dependency order in this repository on 2026-12-23 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all seven listed theorems.
- `Proofs/LehmerCob*.lean` and `Proofs/Check/LehmerCob.lean` were built one module at a time in dependency order in this repository on 2026-12-23 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all five listed theorems.
- `Proofs/LehmerSwap*.lean`, `Proofs/LehmerPi*.lean`, `Proofs/LehmerLim_Defs.lean`, `Proofs/LehmerFin_*.lean`, `Proofs/LehmerDen_*.lean`, `Proofs/LehmerTop*.lean`, and `Proofs/Check/LehmerTop.lean`, together with the modules of the previous items that they import, were built one module at a time in dependency order in a clean copy of this repository on 2026-12-24 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all three listed theorems.
- `Proofs/LehmerAdj_*.lean` and `Proofs/Check/LehmerAdj.lean`, together with the modules of the previous items that they import, were built one module at a time in dependency order in a clean copy of this repository on 2026-12-24 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorem.
- `Proofs/LehmerPin_*.lean`, `Proofs/LehmerPert.lean`, `Proofs/LehmerLast.lean`, and `Proofs/Check/LehmerPin.lean`, together with the modules of the previous items that they import (104 modules), were built one module at a time in dependency order in a clean copy of this repository on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/ThreeRow*.lean` and `Proofs/Check/ThreeRow.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Tandem*.lean` and `Proofs/Check/Tandem.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Hesitating*.lean`, `Proofs/Check/Hesitating.lean`, and `Proofs/Check/HesitatingMarked.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/ParityPairs*.lean` and `Proofs/Check/ParityPairs.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/BetaTree*.lean` and `Proofs/Check/BetaTree.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/DiskTree*.lean` and `Proofs/Check/DiskTree.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/QDiv*.lean` and `Proofs/Check/QDiv.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/StackB{,Order,Tree,Blocks,Main}.lean` and `Proofs/Check/StackB.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Snow{Series,Thread,Main}.lean` and `Proofs/Check/Snow.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Dex{Tree,Tam,Count,Main}.lean` and `Proofs/Check/Dexter.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Sh{Core,First,Late,Comb,Runs,Last,In,Queue,Dev,Main,Count}.lean` and `Proofs/Check/PopShuffle.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Dd{Seq,Sign,Count,Main,Ratio}.lean` and `Proofs/Check/DoubleDescent.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `DoubleDescent.down_up_down_up`, `DoubleDescent.quotient_pattern`, `DoubleDescent.quotient_exception`, `DoubleDescent.dd_eq`, `DoubleDescent.fr_eq`, and `DoubleDescent.sign`.
- `Proofs/Bh{Base,Low,Step,Up,Main}.lean` and `Proofs/Check/Bargain.lean` were built in the same way on 2026-12-26 (peak memory below 1.7 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `Bargain.affine_B_cost`, `Bargain.bl_diff_le`, `Bargain.lower`, and `Bargain.upper`.
- `Proofs/Bd{Base,Move,Term,Main}.lean` and `Proofs/Check/BargainD.lean` were built in the same way on 2026-12-26 (peak memory below 1.7 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `Bargain.affine_D_cost`, `Bargain.dis_special`, `Bargain.main`, and `Bargain.ncard_mid`.
- `Proofs/Ad{Base,Cut,Step,Pair,Main,Formula}.lean` and `Proofs/Check/BargainF.lean` were built in the same way on 2026-12-26 (peak memory 2.0 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `Bargain.affine_D_formula`, `Bargain.exists_step`, `Bargain.low_cut`, `Bargain.dc_eq`, and `Bargain.keeps_iff`.
- `Proofs/Rh{Low,Short,Long,Main,Fin}.lean` and `Proofs/Check/HeightF.lean` were built in the same way on 2026-12-26 (peak memory 1.9 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `Bargain.height_formula`, `Bargain.weighted_height`, `Bargain.finite_height`, `Bargain.finite_C`, `Bargain.stepL`, and `Bargain.stepS`.
- `Proofs/Wo{Base,Pos,Del,Main,Depth}.lean` and `Proofs/Check/ShortBraid.lean` were built in the same way on 2026-12-26 (peak memory 1.8 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `GoodWord.height_eq_length_iff`, `GoodWord.good_count`, `GoodWord.depth_not_reduced`, and `GoodWord.w7_avoid`.
- `Proofs/Gu{Gamma,Weight,Point,Main,Frac,Bessel}.lean` and `Proofs/Check/GammaULC.lean` were built in the same way on 2026-12-26 (peak memory 3.6 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `GammaULC.gamma_ulc`, `GammaULC.order_sharp`, `GammaULC.fr_antidiag`, and `GammaULC.row_ulc`.
- `Proofs/Ko{Orbit,Shen}.lean` and `Proofs/Check/KoShen.lean` were built in the same way on 2026-12-26 (peak memory 1.5 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `Kolakoski.period_ev`, `Kolakoski.shen_general`, `Kolakoski.shen_conjecture_3_4`, `Kolakoski.shen_conjecture_3_4_int`, and `Kolakoski.shen_conjecture_3_7`.
- `kolakoski-group/Proofs/Kg{Alg,Main,Limit}.lean` and `Check/KgLimit.lean` were built on 2026-12-26 (`cd kolakoski-group`, then `lake build Proofs.KgAlg`, `Proofs.KgMain`, `Proofs.KgLimit`, and `Proofs.Check.KgLimit`; peak memory 2.2 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all seven results that the check file lists.
- `Proofs/Ld{Core,Gold}.lean` and `Proofs/Check/LiuDing.lean` were built in dependency order on 2026-12-27 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit (peak memory 1.9 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `LiuDing.isThreeDesign_iff`, `LiuDing.gold_isThreeDesign_iff`, `LiuDing.liu_ding_iff`, and `LiuDing.liu_ding_galoisField`.
- `lced-codes/Proofs/Lc{Core,Main}.lean` and `Check/LcCheck.lean` were built on 2026-12-27 (`cd lced-codes`, then `lake build` for each module in this order; peak memory 2.1 GB, with `LEAN_NUM_THREADS=1`). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all seven results that the check file lists.
- `subspace-orthogonality-coloring/Proofs/Or{Count,Main}.lean` and `Check/OrCheck.lean` were built on 2026-12-27 (`cd subspace-orthogonality-coloring`, then `lake build` for each module in this order; peak memory 2.1 GB, with `LEAN_NUM_THREADS=1`). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all four results that the check file lists.
- `cut-norm-monotonicity/Proofs/Cut{Tab,Mono}.lean` and `Check/CutCheck.lean` were built on 2026-12-27 (`cd cut-norm-monotonicity`, then `lake build` for each module in this order; peak memory 2.6 GB, with `LEAN_NUM_THREADS=1`). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all four results that the check file lists.
- `graph-normalization/Proofs/Ign{Trap,Main}.lean` and `Check/IgnCheck.lean` were built on 2026-12-27 (`cd graph-normalization`, then `lake build` for each module in this order; peak memory 2.2 GB, with `LEAN_NUM_THREADS=1`). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all four results that the check file lists.
- `paving-hyperplanes/Proofs/Ch{Count,Rep,Mat,Main}.lean` and `Check/ChCheck.lean` were built on 2026-12-27 (`cd paving-hyperplanes`, then `lake build` for each module in this order; peak memory 2.4 GB, with `LEAN_NUM_THREADS=1` for the dependencies). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all four results that the check file lists.
- `stack-sorting-socks/Proofs/Sk{Num,GF,Cons,Aba,Main}.lean` and `Check/SkCheck.lean` were built on 2026-12-27 (`cd stack-sorting-socks`, then `lake build` for each module in this order; peak memory 2.1 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all seven results that the check file lists.
- `kemeklis-fertility/Proofs/Km{Defs,Machine,Bridge,Shape,Base,ListTen,ListNine,Gap,Main}.lean` and `Check/KmMain.lean` were built one module at a time in dependency order on 2026-12-27 (`cd kemeklis-fertility`, then `lake build Proofs.KmDefs`, ..., `Proofs.Check.KmMain`; peak memory 3.6 GB). `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `Km.interval_iff`, `Km.isGreatest_missing`, `Km.fertility_le_or_eq`, and `Km.not_kemeklisFertilityConjecture`.
- `Proofs/Pp{Core,Word,Main}.lean` and `Proofs/Check/PalPair.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for `PalPair.finite_PP`, `PalPair.exists_factor`, `PalPair.bon_iff`, `PalPair.bon_not_PP`, and `PalPair.exists_directed`.
- `Proofs/Gr{Code,Word,Stack,Main,Dex}.lean` and `Proofs/Check/Greedy.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/StirIns.lean`, `Proofs/PermWord.lean` and `Proofs/Check/Stirling.lean` were built one module at a time in dependency order on 2026-12-26 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/PolyFace.lean`, `Proofs/Tutte{Word,Path,Faces}.lean`, and `Proofs/Check/TutteFaces.lean` were built one module at a time in dependency order on 2026-12-25 under a 5 GB memory cap in a working copy with the same toolchain and the same Mathlib commit. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Contact{End,Neck,Six,Touch,All}.lean` and `Proofs/Check/ContactAll.lean` were built one module at a time in dependency order on 2026-12-25 under a 5 GB memory cap in a working copy with the same toolchain, the same Mathlib commit, and the same files `Proofs/Contact{Core,Sym,Geo,Main}.lean`. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/Contact{Core,Sym,Geo,Main}.lean` and `Proofs/Check/Contacts.lean` were built one module at a time in dependency order in a clean copy on 2026-12-25 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the listed theorems.
- `Proofs/ToricPath_*.lean`, `Proofs/ToricPath.lean`, `Proofs/Check/ToricPath.lean`, `Proofs/Check/ToricPathPairs.lean`, and `Proofs/Check/ToricPathPatterns.lean` were built one module at a time in dependency order in this repository on 2026-12-23 under a 5 GB memory cap, with the Mathlib packages reused from a local build. Every build ends with "Build completed successfully", and `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for all eleven restated theorems.
- Each chunk file needed up to about 4-5 GB of memory for lake and lean together.

### Axiom checks

Some result files print their own axioms at the end (A001110, A258748, A230032, JIS 08.4.1 companion, JIS 11.6.8, JIS 17.6.3, INTEGERS 20 A78 and its extension `Keith3Adic`, CM 33(2) P5 for A014577 and the nesting depth, Involve 12(7) Conjectures 4.3 and 4.4). For the others, `Proofs/Check/<name>.lean` imports the result and runs `#print axioms` on its main theorems, so only that small file is elaborated:

```sh
lake build Proofs.Check.A262999
lake build Proofs.Check.JIS_08_4_1
lake build Proofs.Check.JIS_14_3_6
lake build Proofs.Check.JIS_14_8_4
lake build Proofs.Check.JIS_13_9_1
lake build Proofs.Check.EJC_28_3_P12
lake build Proofs.Check.EJC_28_3_P12_Long
lake build Proofs.Check.EJC_28_3_P12_Long_M6
lake build Proofs.Check.EJC_28_3_P12_Long_M7
lake build Proofs.Check.EJC_28_3_P12_GenM
lake build Proofs.Check.EJC_28_3_P12_NcA
lake build Proofs.Check.EJC_28_3_P12_NcI
lake build Proofs.Check.RS
lake build Proofs.Check.TD
lake build Proofs.Check.DD
lake build Proofs.Check.DE
lake build Proofs.Check.NCTD
lake build Proofs.Check.CM_33_2_P5
lake build Proofs.Check.MBonacciClosedC
lake build Proofs.Check.FibClosedC
lake build Proofs.Check.GroupSC
lake build Proofs.Check.GroupSC_Joint
lake build Proofs.Check.PermSC
lake build Proofs.Check.LU2109
lake build Proofs.Check.LU55
lake build Proofs.Check.LU56
lake build Proofs.Check.PP
lake build Proofs.Check.PPGen
lake build Proofs.Check.PPGen_NecMul
lake build Proofs.Check.PPGenStar
lake build Proofs.Check.KW_Problem1
lake build Proofs.Check.KW_Problem2
lake build Proofs.Check.KW_Problem6
lake build Proofs.Check.KP_TwoNuclei
lake build Proofs.Check.CLoop_Problem58
lake build Proofs.Check.CLoop58Criterion
lake build Proofs.Check.Crazy205
lake build Proofs.Check.Crazy_Residual
lake build Proofs.Check.Singmaster
lake build Proofs.Check.ZSFlow
lake build Proofs.Check.Leaper
lake build Proofs.Check.MuDivUpper
lake build Proofs.Check.MuDivEq
lake build Proofs.Check.MuDivGen
lake build Proofs.Check.MuDivGen2
lake build Proofs.Check.MuDivGen3
lake build Proofs.Check.Conj3Exist
lake build Proofs.Check.Conj3U
lake build Proofs.Check.Conj3_Unique
lake build Proofs.Check.Conj3V_Main
lake build Proofs.Check.Conj3W_Main
lake build Proofs.Check.Conj4W_Main
lake build Proofs.Check.Conj5W_Main
lake build Proofs.Check.ConjAW_Main
lake build Proofs.Check.BGShuffle
lake build Proofs.Check.KrullPudwell
lake build Proofs.Check.KrullPudwell_Univ
lake build Proofs.Check.GTMAP
lake build Proofs.Check.GTMAPAll
lake build Proofs.Check.SobolewskiConj3
lake build Proofs.Check.FindStat494
lake build Proofs.Check.LehmerHomomesy
lake build Proofs.Check.LehmerChar
lake build Proofs.Check.LehmerEdgeAll
lake build Proofs.Check.LehmerLin4
lake build Proofs.Check.LehmerCob
lake build Proofs.Check.LehmerTop
lake build Proofs.Check.LehmerAdj
lake build Proofs.Check.LehmerPin
lake build Proofs.Check.ThreeRow
lake build Proofs.Check.Tandem
lake build Proofs.Check.Hesitating
lake build Proofs.Check.HesitatingMarked
lake build Proofs.Check.ParityPairs
lake build Proofs.Check.BetaTree
lake build Proofs.Check.DiskTree
lake build Proofs.Check.QDiv
lake build Proofs.Check.Contacts
lake build Proofs.Check.ContactAll
lake build Proofs.Check.TutteFaces
lake build Proofs.Check.StackB
lake build Proofs.Check.Snow
lake build Proofs.Check.Dexter
lake build Proofs.Check.Stirling
lake build Proofs.Check.Greedy
lake build Proofs.Check.PopShuffle
lake build Proofs.Check.PalPair
lake build Proofs.Check.DoubleDescent
lake build Proofs.Check.Bargain
lake build Proofs.Check.BargainD
lake build Proofs.Check.BargainF
lake build Proofs.Check.HeightF
lake build Proofs.Check.ShortBraid
lake build Proofs.Check.GammaULC
lake build Proofs.Check.KoShen
lake build Proofs.Check.TrapezoidA4
lake build Proofs.Check.ToricPath
lake build Proofs.Check.ToricPathPairs
lake build Proofs.Check.ToricPathPatterns
lake build Proofs.Check.BckDouble
lake build Proofs.Check.BicoRankThree
lake build Proofs.Check.ShelfPoly
lake build Proofs.Check.PermAdjMain
lake build Proofs.Check.InclMain
```

Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, and some use fewer: the JIS 14.3.6 counterexamples, `PFDyck.pf_spec` and `kw_vR2_witness` use only `propext` and `Quot.sound`, `Singmaster.coresOf_27744_enum` and `BGShuffle.not_symmetric_6_32` use only `propext`.

To regenerate `Proofs/A262999/*.lean`, run `python scripts/a262999/gen.py`. It needs numpy and about 1.2 GB of memory, and its output is identical to the committed files.

## Provenance

These results were found and formalized with Claude (Anthropic), an AI research assistant, working under the repository owner's direction. The Lean kernel checked every claim listed above as a theorem. The numerical searches in `scripts/` are evidence only, and the text above marks them as such.

## Non-uniqueness of the extremal graph for the Lin–Miao–Guo $A_\alpha$-spread conjecture at $n = 5$, $\alpha = 1/2$

Source: Z. Lin, L. Miao, S. Guo, *The $A_\alpha$-spread of a graph*, Linear Algebra Appl. 606 (2020), 1–22 (restated as Conjecture 1.1 in L. Liu, Y.-Z. Fan, Y. Wang, W. Wang, *On the spread of graph-related matrices*, arXiv:2412.14789, Discrete Math. 350 (2027), 115413); also Conjecture 16 of C. S. Oliveira, L. S. de Lima, N. M. M. de Abreu, S. Kirkland, *Bounds on the $Q$-spread of a graph*, Linear Algebra Appl. 432 (2010), 2342–2351.

The conjecture states that for every connected graph $G$ on $n \ge 5$ vertices and $1/2 \le \alpha < 1$, the $A_\alpha$-spread satisfies $S_\alpha(G) \le S_\alpha(Ki_{n,n-1})$ with equality if and only if $G \cong Ki_{n,n-1}$. While Liu–Fan–Wang–Wang confirmed this for sufficiently large $n$, the equality characterization fails at $n = 5$ and $\alpha = 1/2$ (half the signless Laplacian spread): both $K_5 - e$ (9 edges, degree sequence $(4,4,4,3,3)$) and the join $K_2 \vee \overline{K}_3$ (7 edges, degree sequence $(4,4,2,2,2)$, signless-Laplacian cospectral with $Ki_{5,4}$) are connected, non-isomorphic to $Ki_{5,4}$, and attain the exact same spread $\sqrt{33}/2 = S_{1/2}(Ki_{5,4})$. This refutes `SimpleGraph.LinMiaoGuoSpreadConjecture` from `google-deepmind/formal-papers` (commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`).

The directory `lin-miao-guo-spread` is a separate Lake project depending on `PaperLib` (`v4.36.0`).

**How the proof works.** For each of $Ki_{5,4}$, $K_5 - e$, and $K_2 \vee \overline{K}_3$, the extremal eigenvalues of the signless Laplacian $Q = D + A$ are certified directly by explicit eigenvectors and exact sum-of-squares decompositions of the quadratic forms $\lambda_{\max}\|x\|^2 - x^{\mathsf{T}}Qx$ and $x^{\mathsf{T}}Qx - \lambda_{\min}\|x\|^2$ over $\mathbb{R}$ modulo $(\sqrt{33})^2 = 33$. Non-isomorphism with $Ki_{5,4}$ follows from edge count ($9 \ne 7$) for $K_5 - e$ and absence of a degree-$1$ vertex for $K_2 \vee \overline{K}_3$.

Files (no `native_decide`): `lin-miao-guo-spread/Proofs/SpMain.lean` and `lin-miao-guo-spread/Proofs/Check/SpMain.lean`, which prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

### Fan–Li shifted uniform Ehrhart positivity conjecture (`schubert-conjecture-cf`)

**Statement.** Conjecture 4.4 of N. J. Y. Fan and Y. Li, *On the Ehrhart Polynomial of Schubert Matroids*, Discrete Comput. Geom. 71 (2024), 587–626 (`arXiv:2110.11549v2`; numbered Conjecture 1.3 in v1).

For integers $a, b \ge 1$ and $c \in \mathbb{Z}$, let $F(a,b,c,t)$ be the polynomial enumerating tuples $x \in \{0,\dots,t\}^{a+b}$ with $\sum_i x_i = bt + c$. The conjecture states that $F(a,b,c,t)$ has nonnegative coefficients for all $a,b \ge 1$ if and only if $c \in \{0, 1, -1\}$. The $c = 0$ case is the uniform matroid Ehrhart polynomial $i(U_{b,a+b}, t)$ (proved positive by Ferroni), and $|c| > 1$ fails already at $a = b = 1$ since $F(1,1,c,t) = t + 1 - |c|$. We prove the remaining $c = \pm 1$ cases in full generality, establishing `Papers.arxiv_2110_11549.ConjectureCF` from `google-deepmind/formal-papers-2021` (commit `44d59df0aa601f2129f6a1eab8d44caedfddbccc`).

The directory `schubert-conjecture-cf` is a separate Lake project depending on `arxiv-2110-11549` (`v4.36.0`).

**How the proof works.** By symmetry $F(a,b,-1,t) = F(b,a,1,t)$ it suffices to treat $c = 1$. Writing $n = a + b$, the constant term vanishes and for $1 \le m \le n - 1$ the $t^m$ coefficient equals $\sum_{j=0}^{b-1} P_{n,m,j}(b-j)^m$, where $P_{n,m}(x) = [z^m] \sum_{j=0}^n (-1)^j \binom{n}{j} x^j \binom{z+n-j}{n-1}$. Applying Chu–Vandermonde and the Stirling-number exponential generating function in $\mathbb{Q}[x][[v]]$ yields the exact factorization $P_{n,m}(x) = (1-x)^{m+1} Q_{n,m}(x)$ with $Q_{n,m}(x) = [v^{n-1}]((1-v)^{-2} S(v)^m / m!)$, where $S(v) = \sum_{k \ge 1} ((1 + x + \cdots + x^{k-1})/k) v^k$ has nonnegative polynomial coefficients. Convolving with $\sum_{k \ge 1} k^m x^k = x \tilde{A}_m(x)/(1-x)^{m+1}$ cancels $(1-x)^{m+1}$ and gives $[t^m] F(a,b,1,t) = [x^{b-1}](Q_{n,m}(x) \tilde{A}_m(x)) \ge 0$, where $\tilde{A}_m(x)$ is the Eulerian polynomial.

Files (no `native_decide`): `schubert-conjecture-cf/Proofs/CfGf.lean`, `schubert-conjecture-cf/Proofs/CfMain.lean`, and `schubert-conjecture-cf/Proofs/Check/CfMain.lean`, which prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

### Stable column threshold for integer tetrahedra (`tetrahedra-stable-column`)

**Statement.** Conjecture 4.13 / empirical threshold $\lceil 5.035\,d \rceil$ of J. East, M. Hendriksen, and L. Park, *On the enumeration of integer tetrahedra*, Comput. Geom. 108 (2023), 101915 (`arXiv:2112.00899v1`), formalized as `Papers.arxiv_2112_00899.ConjStableColumn` in `google-deepmind/formal-papers-2021` (commit `44d59df0aa601f2129f6a1eab8d44caedfddbccc`).

The conjecture asserts that for every integer diameter $d \ge 1$ and deficit $k \ge 0$ with $\lceil 5.035\,d \rceil < 6d - k$, the number $t_{6d-k}^d$ of congruence classes of integer tetrahedra of perimeter $6d - k$ and diameter $d$ equals the stable column value $a_k = (k^4 + 42 k^2 + b_k)/96$. We refute this conjecture and prove that the sharp threshold is at least $c^* = 4 + \sqrt{6} - \sqrt{2} \approx 5.03527618 > 5.035$: the explicit 6-tuple with four edges equal to $d$ and two adjacent edges equal to $m$ ($1 \le m \le d$) fails the Cayley–Menger condition (T6) whenever $m^4 + d^4 \ge 4 d^2 m^2$, i.e. $m/d \le (\sqrt{6} - \sqrt{2})/2$. Taking $d = 3657$, $m = 1893$, $k = 3528$ gives $6d - k = 18414 > 18413 = \lceil 5.035 \cdot 3657 \rceil$ with $t_{18414}^{3657} < a_{3528}$, disproving `ConjStableColumn`. Moreover, for every $c < c^*$ and $N \ge 1$, there exist $d \ge N$ and $k$ with $c d < 6d - k$ and $t_{6d-k}^d < a_k$.

The directory `tetrahedra-stable-column` is a separate Lake project depending on `arxiv-2112-00899` (`v4.36.0`).

**How the proof works.** For any pair $(d,m)$ with $1 \le m \le d$ and $4 d^2 m^2 \le m^4 + d^4$, the cleared (T6) difference for the graph with edge multiset $\{d,d,d,d,m,m\}$ (two adjacent edges $m$) factors as $-4 d^4 (d^4 - 4 d^2 m^2 + m^4) \le 0$, so the graph is non-realizable. Its $S_4$-orbit in the space of zero-containing deficit tuples of sum $k = 2(d-m)$ is therefore missed by the equivariant injection from realizable tetrahedra of diameter $d$ and perimeter $6d - k$. Counting orbits via Burnside’s lemma and the $S_4$ conjugacy-class decomposition shows that the total number of deficit orbits equals $a_k$, yielding $t_{6d-k}^d < a_k$.

Files (no `native_decide`): `tetrahedra-stable-column/Proofs/TetRefute.lean` and `tetrahedra-stable-column/Proofs/Check/TetRefute.lean`, which prints the axioms for `Tet.not_conjStableColumn`, `Tet.tnd_lt_of_badGraph`, and `Tet.exists_unstable_above_lt_cStar` (only `propext`, `Classical.choice`, `Quot.sound`).

### Non-concavity of the critical curve for two-range percolation on oriented trees (`percolation-curve-convexity`)

**Statement.** Conjecture 1 (`conj:convexity`) and the Section 3 Yaglom backward-reachability ansatz of O. Couronné, S. Gallo, and L. T. Rolla, *The critical curve of long-range percolation on oriented trees* (`arXiv:2510.03922v3`), formalized as `Papers.arxiv_2510_03922.ConjectureConvexity` and `Papers.arxiv_2510_03922.AssumptionConjecture` in `google-deepmind/formal-papers-2025` (commit `2b76adaaed316373e74e4d8467083fc1f8d8b6c7`).

For two-range oriented bond percolation on a homogeneous $d$-ary tree ($d \ge 2$) with short edges of length $1$ (open probability $p$) and long edges of length $k \ge 2$ (open probability $q$), the critical curve $p \mapsto q_c(p)$ was known to be non-concave near $p = 0$ only for $k = 2$ (from an explicit algebraic formula). We prove unconditionally for every $d \ge 2$ and every $k \ge 2$ that the Yaglom backward-reachability ratio satisfies $r_{p,q} \le \frac{\rho_Q^{-1}+1}{1-q} p$ for all $p,q \in (0,1)$, and $r_{p,q} \le (4d+2)p$ on the Section 3 window $p < 1/(2d)$, $1/(2d^k) < q < 2/d^k$. This yields `AssumptionConjecture d hd k` with $k$-independent constant $C = 5d + 2$, the right derivative $q_c'(0^+) = -d^{1-k}$, and `ConjectureConvexity d k` for all $d \ge 2, k \ge 2$.

The directory `percolation-curve-convexity` is a separate Lake project depending on `arxiv-2510-03922` (`v4.36.0`).

**How the proof works.** For the left Perron eigenvector $\lambda$ of the transition submatrix $Q(p,q)$ on $\{0,1\}^k \setminus \{\mathbf{0}\}$ with eigenvalue $\rho = \rho_Q(p,q) > 0$, summing the eigenvalue equation over cylinder events whose last $k - 1$ coordinates are not all zero gives shift conservation: $\rho \lambda(P \circ \mathrm{dropLast}) = \lambda(P \circ \mathrm{dropFirst})$. Applying this to single-bit and adjacent-pair marginals yields $a_{k-1} = \rho^{k-1} a_0$ and $b_{k-2} = \rho^{k-2} b_0$. Combining the last-bit transition identity $\rho a_{k-1} = p a_{k-1} + q a_0 - pq a_{0,k-1}$ gives $q < \rho^k$ unconditionally. Eliminating $b_0$ and $b_{k-2}$ between the one-step bounds $\rho a_{0,k-1} \le p a_{k-1} + q b_0$ and $\rho b_{k-2} \le p a_{k-1} + q a_{0,k-1}$ gives $(\rho^k - q^2) a_{0,k-1} \le p(\rho^{k-1} + q) a_{k-1}$, whence $r_{p,q} = a_{0,k-1}/a_{k-1} \le \frac{\rho^{-1}+1}{1-q} p$.

Files (no `native_decide`): `percolation-curve-convexity/Proofs/PercMain.lean` and `percolation-curve-convexity/Proofs/Check/PercMain.lean`, which prints the axioms for `Perc.yaglomBackRatio_le_universal`, `Perc.yaglomBackRatio_le_all`, `Perc.assumptionConjecture_all`, `Perc.hasDerivWithinAt_qc_zero_all`, and `Perc.conjectureConvexity_all` (only `propext`, `Classical.choice`, `Quot.sound`).

### Reduced complemented zero-divisor graphs of commutative semigroups (`reduced-zero-divisor-graph`)

Resolves Conjectures 1.1 and 1.2 of C. Bender, P. Cappaert, R. DeCoste, and L. DeMeyer, *Complemented zero-divisor graphs associated with finite commutative semigroups* (Comm. Algebra 52(7), 2024, 2852–2867; restated in `arXiv:2506.16919` and `arXiv:2604.15535`), without assuming finiteness of the semigroup.

For any commutative semigroup $S$ with $0$ whose zero-divisor graph $G(S)$ is complemented and has clique number $\omega(G(S)) = n \ge 3$: (1) $G(S)$ is uniquely complemented (`ZdgConj11.isUniquelyComplemented_main`, lifting the finite-case algebraic proof in `lefttosolve2/open-math-agents` commit `7ace6e6` to arbitrary semigroups), and (2) the reduced graph $G_r(S)$ (quotient of $G(S)$ by open-neighborhood equivalence $u \sim v \iff N(u) = N(v)$) is isomorphic to $G(\mathcal{P}(n))$ (`ZdgConj11.reducedGraph_iso_infSemigroup_fin`, `reducedGraph_iso_infSemigroup_cliqueNum`, `reducedGraph_iso_infSemigroup_finite`). We also formally refute the published counterexample $\mathcal{P}(3) \times \mathbb{Z}_4$ of Khiste, Tarte, and Joshi (`arXiv:2506.16919`, *Bull. Aust. Math. Soc.* 113 (2026), 189–193) by proving $G(\mathcal{P}(3) \times \mathbb{Z}_4)$ is not complemented (`ZdgConj11.ktj_not_isComplemented`), and exhibit an $8$-element complemented semigroup with $\omega(G(S)) = 3$ containing a nonzero nilpotent element $6^2 = 0$ (`ZdgConj11.nonReduced_complemented_witness`), showing that the hypotheses do not imply reducedness.

The directory `reduced-zero-divisor-graph` is a separate Lake project depending on `PaperLib` (`google-deepmind/formal-papers` commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, Lean `v4.36.0`).

**How the proof works.** Because nonzero nilpotents can coexist with complementedness and $\omega \ge 3$, open-neighborhood equivalence need not be a semigroup congruence. Instead we lift the clique-complement calculus directly to open-neighborhood classes: fixing a maximum $n$-clique $a_1,\dots,a_n$ with orthogonal partners $b_1,\dots,b_n$, every $N(b_i)$ equals the open-neighborhood class $[a_i]$, multiplication by $b_j$ ($j \ne i$) preserves $[a_i]$, each square $b_k^2$ is orthogonal to $a_k$ (whence $N(b_k^2) = N(b_k)$), and $\prod_{r=1}^n b_r = 0$. Without assuming idempotence, subset products $u_I = \prod_{r \in I} b_r$ ($\emptyset \subsetneq I \subsetneq [n]$) satisfy $u_I u_J = 0 \iff I \cup J = [n]$ and $u_I \perp u_{I^c}$. A direct DeMeyer–DeMeyer neighborhood-covering argument shows every vertex of $G(S)$ shares its open neighborhood with a unique $u_I$, yielding $G_r(S) \simeq_g G(\mathcal{P}(n))$.

Files (kernel verification only): `reduced-zero-divisor-graph/Proofs/ZdgConj12.lean`, `ZdgProducts.lean`, `ZdgMain.lean`, `ZdgWitness.lean`, and `Check/ZdgMain.lean`, which prints the axioms for all six exported theorems (`propext`, `Classical.choice`, `Quot.sound` only).

### Independence number of the commuting graph of $2 \times 2$ upper triangular matrices (`Proofs/TrMain.lean`)

Resolves the open question posed at the end of H. Cheraghpour, N. M. Ghosseiri, M. Jafari, and F. Seyfpour, *On commuting graphs of triangular rings* (`arXiv:2402.12619v1`), corrects Corollary 2.9 of that paper, and characterizes finite commutative principal ideal rings via their upper triangular commuting graph.

For every integer $n \ge 2$, the commuting graph $\Gamma(\mathrm{Tr}(\mathbb{Z}_n))$ of the ring of $2 \times 2$ upper triangular matrices over $\mathbb{Z}_n$ satisfies $\alpha(\Gamma(\mathrm{Tr}(\mathbb{Z}_n))) = \theta(\Gamma(\mathrm{Tr}(\mathbb{Z}_n))) = |\mathbb{P}^1(\mathbb{Z}_n)| = \psi(n) = n \prod_{p \mid n}(1 + 1/p)$ (the Dedekind $\psi$ function; `TriCommGraph.upperTriSubring_zmod_indepNum_and_cliqueCoverNum`). This strictly refutes both the authors' guess $n \varphi(n)(2n - \varphi(n))$ for every $n \ge 2$ (`TriCommGraph.upperTriSubring_zmod_lt_guess`) and Corollary 2.9 claiming $\alpha(\Gamma(\mathrm{Tr}(\mathbb{Z}_{p^k}))) = p^k(p^{2k} - p^{2k-2})$ for every prime $p$ and $k \ge 2$ (`TriCommGraph.upperTriSubring_zmod_prime_pow_lt_cor29`). More generally, for every finite nontrivial commutative ring $R$, we have $|\mathbb{P}^1(R)| \le \alpha(\Gamma(\mathrm{Tr}(R))) \le \theta(\Gamma(\mathrm{Tr}(R)))$, and equality $\alpha = |\mathbb{P}^1(R)|$ holds if and only if $\theta = |\mathbb{P}^1(R)|$, if and only if every pair $(x,y) in R^2$ is a scalar multiple of a unimodular pair, if and only if $R$ is a principal ideal ring (`TriCommGraph.upperTriSubring_isPrincipalIdealRing_tfae`). On the minimal non-PIR local ring $R_8 = \mathbb{F}_2[x,y]/(x,y)^2$ of order $8$, we verify $|\mathbb{P}^1(R_8)| = 12$ and $\alpha(\Gamma(\mathrm{Tr}(R_8))) = \theta(\Gamma(\mathrm{Tr}(R_8))) = 13$ (`TriCommGraph.R8.not_isPrincipalIdealRing`, `R8.card_projLine`, `upperTriSubring_r8_indepNum_and_cliqueCoverNum`).

Files (Lean `v4.36.0`, Mathlib `v4.36.0`, no `native_decide`): `Proofs/TrDefs.lean`, `Proofs/TrPIR.lean`, `Proofs/TrZMod.lean`, `Proofs/TrWitness.lean`, `Proofs/TrMain.lean`, and `Proofs/Check/TrMain.lean`, which prints the axioms for all thirteen exported theorems (`propext`, `Classical.choice`, `Quot.sound` only).

---

### Infinite rings whose zero-divisor graphs have finite determining number (`Proofs/DetMain.lean`)

Answers Problem 5.1 of M. Sabeel K and K. Paramasivam (*Ars Combinatoria* 168 (2026), 29–48, `arXiv:2308.00796`): for every `k` there is an infinite commutative ring `R`, not an integral domain, with `Det(Γ(R)) = k` (`ZeroDivDet.exists_infinite_detNum_eq`). The ring is `B × F₂^(2^k)` with `B` an infinite atomless rigid Boolean ring (`exists_rigid_atomless_booleanRing`); the existence of rigid Boolean algebras is classical (Jónsson 1951). Also `Det(Γ(B × F₂^m)) = ⌈log₂ m⌉` (`detNum_prod_fin`).

Files (Lean `v4.36.0`, Mathlib `v4.36.0`): `Proofs/DetDefs.lean`, `Proofs/DetProd.lean`, `Proofs/DetRigidAlg.lean`, `Proofs/DetMain.lean`, and `Proofs/Check/DetMain.lean`, which prints the axioms (`propext`, `Classical.choice`, `Quot.sound` only).

### Clique number of the zero-divisor graph of Lipschitz quaternions modulo N (`Proofs/ZdgQuaternion.lean`)

B. A. Rather, *Block structure and spectrum of zero-divisor graphs of Lipschitz quaternion rings modulo n*, arXiv:2603.20947v2, Open Problem 8.3, asks for the clique number and the characteristic polynomial of the graph modulo $2^t$. The clique-number part: it equals $4^t-1$ for every $t\ge 2$. More generally it equals $N^2-1$ for every $N\ge 3$ of the form $m^2$ or $2m^2$, and in any finite ring of order at most $S^2$ ($S\ge 5$) with a symmetric generating character, a set of nonzero elements annihilating pairwise on one side has at most $S-1$ elements. The characteristic polynomial is not treated.

Files (Lean `v4.36.0`, Mathlib `v4.36.0`): `Proofs/ZdgQuaternion.lean` and `Proofs/Check/ZdgQuaternion.lean`, which prints the axioms (`propext`, `Classical.choice`, `Quot.sound` only).

**Version 2 (`Proofs/ZdgChain.lean`).** For every finite commutative chain ring `R` with residue field of order `q` and nilpotency index `t`, the zero-divisor graph of `M₂(R)` has clique number `q^(2t) - 1` if `t` is even and `q^(2t-1) + 1` if `t` is odd (`ZdgChain.cliqueNum_matrix`). Hence for odd primes `p` the Lipschitz quaternions modulo `p^t` have clique number `p^(2t) - 1` or `p^(2t-1) + 1` (`ZdgChain.cliqueNum_zdg_odd_prime_pow`).

The clique number of this graph for `N = 2^t` is also announced, without a value in the abstract, by G. Govind and Chithra A. V. (SSRN `10.2139/ssrn.6919458`, June 2026).

### Knit degree of finite monogenic inverse semigroups (`Proofs/KnitDegree.lean`)

T. Paulista (`arXiv:2511.10612v1`, Problem 7.2) asked whether some inverse semigroup has knit degree greater than 1. This was answered by R. Ramirez (DOI `10.20944/preprints202609.2099.v1`, 2026-09-24), including an example of order 16 and the fact that only the values 1 and 2 occur. This file proves that answer independently (`KnitMono.exists_inverse_semigroup_knitDegree_two`) and classifies all finite monogenic inverse semigroups: for index `k` and period `n`: there is no left path if `k ≤ 2` (`no_leftPath`), the knit degree is 2 if `k = 3` and `n ≥ 3` (`knitDegree_three`), and 1 if `k ≥ 4`, or `k = 3` and `n ≤ 2` (`knitDegree_one`).

`Proofs/Check/KnitDegree.lean` prints the axioms (`propext`, `Classical.choice`, `Quot.sound` only).

### Clique numbers of zero-divisor graphs of 3×3 matrices over finite chain rings (`Proofs/ZdgM3Chain.lean`)

For a finite commutative chain ring `R` with residue field of order `q` and nilpotency index `t`, the zero-divisor graph of `M_3(R)` has clique number `q^(9t/2) - 1` if `t` is even and `(2q² - q) q^(9(t-1)/2) + 2` if `t` is odd (`ZdgM3Chain.cliqueNum_matrix`; `ZdgM3Chain.cliqueNum_zmod` for `Z/p^t`).

### Clique numbers of zero-divisor graphs of 4×4 matrices over finite chain rings (`Proofs/ZdgM4Chain.lean`)

For the same rings, the zero-divisor graph of `M_4(R)` has clique number `q^(8t) - 1` if `t` is even and `(q⁴ + 2q³ - 2q²) q^(8(t-1)) + 3` if `t` is odd (`ZdgM4Chain.cliqueNum_matrix`, `ZdgM4Chain.cliqueNum_zmod`); over a field, a clique of square-zero matrices together with `0` has at most `q⁴ + 2q³ - 2q²` elements (`ZdgM4Chain.field_base`).

### Weakly perfect zero-divisor graphs of 2×2 matrix rings (`Proofs/ZdgEven.lean`)

If every local factor of a finite commutative principal ideal ring `R` has even nilpotency index, then the zero-divisor graph of `M₂(R)` has chromatic number equal to its clique number (`ZdgEven.chromaticNumber_pir`). In particular `χ = ω = n⁴ - 1` for `R = Z/n²` (`ZdgEven.chromaticNumber_zmod_sq`).

### Chromatic numbers for odd nilpotency index (`Proofs/ZdgOdd.lean`, `Proofs/ZdgChi.lean`)

For a finite commutative chain ring with residue field of order `q` and odd nilpotency index `t`, the zero-divisor graph of `M₂(R)` has chromatic number `q^(2t-1) - 1 + sp(q+1)` and clique number `q^(2t-1) + 1`, where `sp(n)` is the least `k` with `n ≤ C(k, ⌊k/2⌋)`; so it is not weakly perfect. `ZdgChi.chromaticNumber_zdg` is the case of a field (`t = 1`), `ZdgOdd.chromaticNumber_chain` the case `t ≥ 3`, and `ZdgOdd.chromaticNumber_zmod` specialises it to `Z/p^t`. Together with `ZdgEven` this gives, for finite chain rings: `χ = ω` if and only if `t` is even.

### Chromatic numbers over every finite principal ideal ring (`Proofs/ZdgProd.lean`)

Let `R` be a finite product of finite chain rings with residue fields of order `qᵢ` and nilpotency indices `tᵢ`, and let `μᵢ = qᵢ^(2tᵢ)` or `qᵢ^(2tᵢ-1)` according as `tᵢ` is even or odd. Then `χ(Γ(M₂(R))) = ∏ μᵢ - 1 + ∑ sp(qᵢ+1)`, the sum over the odd `tᵢ` (`ZdgProd.chromaticNumber_pir`), and the graph is weakly perfect if and only if every `tᵢ` is even (`ZdgProd.weaklyPerfect_iff`). For `R = Z/m` this is `m²/s - 1 + ∑_{p ∣ s} sp(p+1)`, where `s` is the product of the primes dividing `m` to an odd power (`ZdgProd.chromaticNumber_zmod`).

### Clique numbers of zero-divisor graphs of matrices over finite principal ideal rings (`Proofs/ZdgPIR.lean`)

For a finite product `R` of finite chain rings `S_i` (every finite commutative principal ideal ring) and `n ∈ {2, 3, 4}`, with `n = 2` or at most one `S_i` of odd nilpotency index, the clique number of the zero-divisor graph of `M_n(R)` is the product of the square-zero parts of the factors plus `n` times the number of factors of odd index, minus 1 (`ZdgPIR.cliqueNum_matrix_pir`). For `n = 2` and `R = Z/m` it is `m²/s + 2ν(s) - 1`, where `s` is the product of the primes dividing `m` to an odd power and `ν(s)` is their number (`ZdgPIR.cliqueNum_two_zmod'`).

### Clique numbers of zero-divisor graphs of 3×3 and 4×4 matrices over a finite field (`Proofs/ZdgMat3.lean`, `Proofs/ZdgMat4Graph.lean`)

A. Đurić, S. Jevđenić and N. Stopar, *Compressed zero-divisor graphs of matrix rings over finite fields*, arXiv:1810.02776, Question 3.8, asks for the clique number of the undirected compressed zero-divisor graph of `M_n(F_q)`. For `n = 3` it is `2q + 5` (`ZdgMat3.cliqueNum_czdg`); if every vertex of a clique must also carry a loop it is `2q + 2` (`ZdgMat3.loopClique_czdg`). The zero-divisor graph of `M_3(F_q)` itself has clique number `2q² - q + 2` (`ZdgMat3.cliqueNum_mzdg`). The upper bounds come from a weighted bound on point-line pairs of a projective plane (`Proofs/ZdgInc.lean`). 

For `n = 4` the clique number of the compressed graph is `3q² + 2q + 7` (`ZdgMat4.cliqueNum_czdg`), with the upper bound for subspace pairs in `PG(3,q)` as `ZdgMat4.model`; files `Proofs/ZdgMat4.lean`, `Proofs/ZdgMat4Main.lean`, `Proofs/ZdgMat4Graph.lean` and `Proofs/Check/ZdgMat4.lean`. The zero-divisor graph of `M_4(F_q)` itself has clique number `q⁴ + 2q³ - 2q² + 3` (`ZdgMat4.cliqueNum_mzdg`, `Proofs/ZdgMat4Gamma.lean`, `Proofs/Check/ZdgMat4Gamma.lean`). The cases `n ≥ 5` are not treated.

### Well-covered generalized unit graphs of finite rings (`Proofs/GenUnitMain.lean`)

S. Rahimi and A. Nikseresht (`arXiv:2404.07189`, Problem 2.14) ask for the finite rings whose generalized unit graph (distinct `x, y` adjacent when `x + u y` is a unit for some unit `u`) is well-covered or Cohen-Macaulay. It is well-covered exactly when `R` is a field or `R/J(R)` is Boolean (`GenUnit.wellCovered_iff`). The Cohen-Macaulay rings are the fields and the finite Boolean rings: `GenUnit.not_one_diff_of_radical` and `GenUnit.maxIndep_iff_of_radical_eq_bot` give the combinatorial input; the standard facts about Cohen-Macaulay and shellable complexes are not formalized.

Files: `Proofs/GenUnit.lean`, `Proofs/GenUnitMain.lean`, `Proofs/Check/GenUnit.lean`, which prints the axioms (`propext`, `Classical.choice`, `Quot.sound` only).

### Domination and total domination in unit graphs (`Proofs/UnitDom.lean`, `Proofs/UnitDomZ.lean`)

T. Du and A. Gan (*Axioms* 14 (2025), 399) ask two questions about the unit graph (distinct `x, y` adjacent when `x + y` is a unit). Open problem 2: is `γ = γ_t` when the Jacobson radical is nonzero? Yes, for every ring (`UnitDom.domNum_eq_totalDomNum`). Open problem 1: is `γ(G(Z_n)) = γ_t(G(Z_n))` for squarefree `n` with at least five prime factors? No: for `n = 210p` with any prime `p ≥ 11`, `γ = 13` and `γ_t = 14` (`UnitDom.domNum_and_totalDomNum`, `UnitDom.domNum_lt_totalDomNum`).

Files: `Proofs/UnitDom.lean`, `Proofs/UnitDomZ.lean`, `Proofs/UnitDomExact.lean`, `Proofs/Check/UnitDom.lean`, which prints the axioms (`propext`, `Classical.choice`, `Quot.sound` only).

### Vertex connectivity of unit graphs (`Proofs/UnitConn.lean`, `Proofs/UnitConnRing.lean`)

A. Alsaluli, W. Fakieh and H. Alashwali (*Axioms* 13 (2024), 873) conjecture that for odd `n` with least prime `p` the unit graph of `Z_n` has vertex connectivity `(p - 2) n / p`. Both conjectures are false (`UnitConn.not_conjectureI` at `n = 2431`, `UnitConn.not_conjectureII` at `n = 25025`). For every finite commutative ring in which `2` is a unit the connectivity is the minimum of `(|R| / ∏ q) (∏ (q - 1) - 1)` over nonempty sets of maximal ideals with residue fields of order `q` (`UnitConn.vertex_connectivity`).

Files: `Proofs/UnitConn.lean`, `Proofs/UnitConnRing.lean`, `Proofs/Check/UnitConn.lean`, which prints the axioms (`propext`, `Classical.choice`, `Quot.sound` only).

### Chromatic number over M₃(F_q) (`Proofs/ZdgM3Chi.lean`)

For the field with `q` elements the zero-divisor graph of `M₃(F_q)` has clique number `2q² - q + 2`, while its chromatic number is at least `(q² - 1)(q² + q + 1) / (⌊√(q³)⌋ + 1)`, of order `q^(5/2)` (`ZdgM3Chi.le_chromaticNumber`). Hence `C·ω < χ` whenever `q > 16C²` (`ZdgM3Chi.mul_cliqueNum_lt_chromaticNumber`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/ZdgM3Chi.lean`).

For `q = r²` the order is sharp up to a logarithm: with `n = (q² - 1)(q² + q + 1)` the graph is colourable with `(n / (r³ - r) + 1)(log₂ n + 1) + q² + q + 2` colours (`ZdgM3Up.colorable_of_card_sq`, `Proofs/ZdgM3Up.lean`), so `χ = O(q^(5/2) log q)`.

### Clique and chromatic numbers over M_n(F_q) (`Proofs/ZdgMnOdd.lean`, `Proofs/ZdgMnClique.lean`)

For every `n` the clique number of the zero-divisor graph of `M_n(F_q)` lies between `q^⌊n²/4⌋ - 1` (`ZdgMnClique.le_cliqueNum`) and `c_n q^⌊n²/4⌋` (`ZdgMnClique.cliqueNum_le`). For `n = 2k+1` the chromatic number is at least `[k+1]² |GL_k(F_q)| / (1 + √q [k])`, of order `q^(k²+k+1/2)`, where `[m] = 1 + q + ... + q^(m-1)` (`ZdgMnOdd.le_chromaticNumber`). Hence `C·ω < χ` for every odd `n ≥ 3` and all large `q` (`ZdgMnClique.mul_cliqueNum_lt_chromaticNumber`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/ZdgMnOdd.lean`, `Proofs/Check/ZdgMnClique.lean`).

### Clique numbers over local rings with m^2 = 0 (`Proofs/ZdgSqZero.lean`)

Let `R` be a finite commutative local ring whose maximal ideal `m` is nonzero with `m^2 = 0`, with residue field of order `q` and `|m| = μ`, and let `n ≥ 2`. The clique number of the zero-divisor graph of `M_n(R)` is at least `μ^(n^2) - 1` (`ZdgSqZero.le_cliqueNum`), at most `(2 + 8 n 2^n) μ^(n^2)` (`ZdgSqZero.cliqueNum_le`), and equal to `μ^(n^2) - 1` when `q ≥ 5 + 8 n 2^n` (`ZdgSqZero.cliqueNum_eq`), or for every `q` when `m` is not principal (`ZdgSqZero.cliqueNum_eq_of_not_principal`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/ZdgSqZero.lean`).

## A131685 (`Proofs/A131685.lean`)

`a(n)` is the smallest positive `m` such that `m·∏_{k=1}^n (i^k+k)/n!` is an integer for all `i ≥ 0`. A 2007 comment says that no term appears to be divisible by 3. This is false: the smallest `n` with `3 ∣ a(n)` is 246 (`A131685.isLeast_three_dvd`), and `3 ∣ a(3^E)` for every `E ≥ 6` (`A131685.three_dvd_pow`), so infinitely many terms are divisible by 3. Every term is odd (`A131685.odd_a`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/A131685.lean`).

## A045590 and A057490 (`Proofs/A045590.lean`, `Proofs/A057490.lean`)

Two questions of Robert Israel from the OEIS. Is 1 the only term of A045590 (`k` divides `5^k + 4^k`) not divisible by 3? Yes: every term greater than 1 is divisible by 3 (`A045590.three_dvd`); more generally, for coprime `a`, `b` and `k > 1` dividing `a^k + b^k`, the least prime factor of `k` divides `a + b` (`A045590.minFac_dvd_add`). Is 1 the only term of A057490 (`k` divides `2^k + ... + 8^k`) not divisible by 5 or 7? No: `12317783 = 53 * 232411` is a term (`A057490.exists_other`). Axioms: `propext`, `Classical.choice`, `Quot.sound` for A045590 and `propext` for A057490 (`Proofs/Check/`).

## Permutation Wordle (`permutation-wordle/`)

A. Hiveley, *Experimenting with Permutation Wordle*, J. Integer Seq. 29 (2026), Article 26.1.7, conjectures that the cyclic shift strictly maximizes the cubic coefficient among deranged strategies (Conjecture 6; 4.2 in arXiv:2506.23452). As stated it is false, since the leftward cyclic shift has the same generating polynomial (shown in [formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025), which states the corrected form). The corrected form is true: equality holds only for the two cyclic shifts (`coeff_three_eq_iff`, `bestCubicConjectureUpToReversal_holds`). The inequality alone also follows from Theorem 10 of Kutin, Smithline and Vatter, arXiv:2609.01874; uniqueness for inductive strategies was formalized earlier in [atlas-lean #20147](https://github.com/facebookresearch/atlas-lean/pull/20147). `Defs`, `Basic`, `RhoOne` and `CubicBest` are vendored from formal-papers-2025 (Apache-2.0, `Proofs/Wordle/LICENSE`); the new proofs are `Proofs/Wordle/Cubic.lean` and `Proofs/Wordle/Ties.lean`. Uniqueness does not persist for more guesses: a cyclic strategy that differs from the cyclic shift only on wrong sets of size at most `K` solves exactly the same secrets within `r ≤ n` guesses once `K (n - r + (K-1)(K-2)/2) < n` (`solved_iff_cyclicShift`); for example reversing the size-3 component gives a third optimal strategy for `r = n - 1`, `n ≥ 7` (`reverseThree_tie`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/WordleCubic.lean`).

## Rowland's binomial coefficient conjecture (`Proofs/RowlandBinom.lean`)

E. Rowland, *Two binomial coefficient conjectures*, arXiv:1102.1464 (2011), Section 3, conjectures a base-2 characterization of the parity of `(2/n)*C(n, 2p) - ((p+1)(n_1-1)/p)*delta_{p|n}` for odd primes `p` (Conjecture 2) and asks whether the formula generalizes to `frac((1/n)*C(n, pq))`. We prove Conjecture 2 (`RowlandBinom.rowland_conjecture_2`), showing that the expression is an integer (`RowlandBinom.rowlandExpr_isInt`), that its parity is the parity of `C(n - 1, 2p - 1)` (`RowlandBinom.rowlandExpr_odd_iff_choose_odd`), that Rowland's truncated-shift sum is an exact identity in `N` with bit-spreading into the zero bits of `2p - 1` (`RowlandBinom.rowlandSum_eq_bitSpread`), and that the exceptional condition reduces to the bitwise test `(n - 1) &&& (2p - 1) = 2p - 1` (`RowlandBinom.odd_choose_iff_and`, `RowlandBinom.rowland_fract_2p`). For every squarefree `m >= 1` (in particular `m = pq`, `RowlandBinom.fract_choose_div_mul_primes`), we prove the partial-fraction formula for `frac((1/n)*C(n, m))` (`RowlandBinom.fract_choose_div_squarefree`), its periodicity (`RowlandBinom.fract_choose_div_periodic`, `RowlandBinom.dvd_choose_periodic`), and the exact count per period of `n` dividing `C(n, m)` (`RowlandBinom.card_dvd_choose_squarefree`, `RowlandBinom.card_dvd_choose_two_mul_prime`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/RowlandBinom.lean`).

## Cherly's conjecture on m-times persymmetric matrices (`Proofs/PersymmetricRank.lean`)

J. Cherly, *On a conjecture concerning the fraction of invertible m-times persymmetric matrices over F_2*, arXiv:1008.4048 (2010), eq. (2.1), conjectures that for positive integers `s_1, ..., s_m` with `delta = s_1 + ... + s_m <= k`, the number of rank-`delta` `m`-times persymmetric (stacked Hankel) `delta x k` matrices over `F_2` is `2^(delta - m) * prod_{j=1}^m (2^k - 2^(delta - j))`, so that for `delta = k` the fraction of invertible matrices is `prod_{j=1}^m (1 - 2^(-j))`. We prove the conjecture over every finite field `F` of cardinality `q` via a field-extension dual-action and anti-triangular elimination argument (`PersymmetricRank.card_ESet`, `PersymmetricRank.card_fullRankParam`, `PersymmetricRank.card_fullRank_persymmetric`, `PersymmetricRank.card_invertible_persymmetric`), obtaining the general full-rank fraction `prod_{j=1}^m (1 - q^(-(k - delta + j)))` (`PersymmetricRank.fraction_fullRank_persymmetric`, `PersymmetricRank.fraction_invertible_persymmetric`) and specializing to Cherly's `F_2` statements (`PersymmetricRank.cherly_conjecture_F2`, `PersymmetricRank.cherly_invertible_fraction_F2`). Axioms: `propext`, `Classical.choice`, `Quot.sound` (`Proofs/Check/PersymmetricRank.lean`).
