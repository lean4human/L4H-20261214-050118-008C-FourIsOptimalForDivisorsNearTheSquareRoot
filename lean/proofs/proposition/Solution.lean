import Target
import DivisorWitnesses

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hBound : (5 : ℕ) ≤ 4 := h.2 (by
    simpa only [Set.infinite_coe_iff] using ErdosLean.Erdos887.fiveInWindow)
  omega
