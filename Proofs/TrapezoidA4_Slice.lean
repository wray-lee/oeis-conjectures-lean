import Proofs.TrapezoidA4_Engine

/-! One row of the finite check, split by the value of the second gap. -/

namespace TrapezoidA4

/-- The part of `checkRow` with the first two gaps fixed. -/
def checkSlice (C m : ℕ) (ts : List Term) (a b : ℕ) : Bool :=
  let t1 := ts.filter (alive known1 (St 0 0 0 a 0))
  let t2 := t1.filter (alive known2 (St 0 0 (a + b) a 0))
  (List.range (C + 1)).all fun c =>
    let t3 := t2.filter (alive known3 (St 0 (a + b + c) (a + b) a 0))
    (List.range (C + 1)).all fun d =>
      let t4 := t3.filter (alive known4 (St (a + b + c + d) (a + b + c) (a + b) a 0))
      (List.range (C + 1)).all fun e =>
        !admissible C m a b c d e || flat C a b c d e (total (G a b c d e) t4)

theorem checkRow_of_slices {C m : ℕ} {ts : List Term} {a : ℕ}
    (h : ∀ b < C + 1, checkSlice C m ts a b = true) : checkRow C m ts a = true :=
  List.all_eq_true.2 fun b hb => h b (List.mem_range.1 hb)

end TrapezoidA4
