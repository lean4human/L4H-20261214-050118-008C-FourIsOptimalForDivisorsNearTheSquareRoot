import Mathlib

def wishpool_target_prop : Prop := (
IsGreatest {K : ℕ | ∃ C : ℝ, 0 < C ∧
  Infinite {n : ℕ | K ≤
    ((Finset.Ioo
      (Nat.floor (Real.sqrt (n : ℝ)))
      (Nat.ceil (Real.sqrt (n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)))).filter
      (fun d => d ∣ n)).card}} 4
)
