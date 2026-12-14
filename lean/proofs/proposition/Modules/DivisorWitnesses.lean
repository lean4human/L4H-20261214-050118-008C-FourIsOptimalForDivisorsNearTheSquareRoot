/-
SPDX-License-Identifier: Apache-2.0
Source: mnn31/erdos-lean at 5cb725981b3ad137103ef908eb6ecff9e7ed9bdf, ErdosLean/Erdos887.lean.
This adaptation retains the five-divisor Pell construction and replaces the target interface.
License text: https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib

open Filter Finset Real

namespace ErdosLean.Erdos887

/-- A divisor `d` of `n` with `n < d²` and `d < √n + C n^{1/4}` lies in the counted set. -/
lemma mem_window (n d : ℕ) (B : ℝ) (hdvd : d ∣ n) (hlo : n < d ^ 2) (hhi : (d : ℝ) < B) :
    d ∈ ({d ∈ Ioo ⌊√(n : ℝ)⌋₊ ⌈B⌉₊ | d ∣ n} : Finset ℕ) := by
  rw [Finset.mem_filter, Finset.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, hdvd⟩
  · rw [Nat.floor_lt (Real.sqrt_nonneg _)]
    have hd : (0 : ℝ) < d := by
      have : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; simp at hlo
        · exact h
      exact_mod_cast this
    rw [Real.sqrt_lt' hd]
    exact_mod_cast hlo
  · exact Nat.lt_ceil.mpr hhi

namespace Rosenfeld4

/-- `(x² - 1)(x² - 4)(x² - 16)(x² - 49)` with `x = w + 7`. -/
def N (w : ℕ) : ℕ := w * (w + 3) * (w + 5) * (w + 6) * (w + 8) * (w + 9) * (w + 11) * (w + 14)

/-- Solutions of `z² - 56 x² = 65`, starting from `(37, 277)`, as pairs `(x, z)`. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (37, 277)
  | k + 1 => (15 * (pell k).1 + 2 * (pell k).2, 112 * (pell k).1 + 15 * (pell k).2)

lemma pell_spec (k : ℕ) :
    (pell k).2 ^ 2 = 56 * (pell k).1 ^ 2 + 65 ∧ 37 ≤ (pell k).1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [pell]
    constructor
    · linear_combination h1
    · omega

lemma pell_strictMono : StrictMono (fun k => (pell k).1) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := (pell_spec k).2
  simp only [pell]
  omega

lemma N_strictMono : StrictMono N := by
  refine strictMono_nat_of_lt_succ fun w => ?_
  unfold N
  have h1 : w * (w + 3) < (w + 1) * (w + 1 + 3) := by nlinarith
  calc w * (w + 3) * (w + 5) * (w + 6) * (w + 8) * (w + 9) * (w + 11) * (w + 14)
      < (w + 1) * (w + 1 + 3) * (w + 5) * (w + 6) * (w + 8) * (w + 9) * (w + 11) * (w + 14) := by
        gcongr
    _ ≤ (w + 1) * (w + 1 + 3) * (w + 1 + 5) * (w + 1 + 6) * (w + 1 + 8) * (w + 1 + 9) *
          (w + 1 + 11) * (w + 1 + 14) := by
        gcongr <;> omega

lemma key (w z : ℕ) (hw : 30 ≤ w) (hz : z ^ 2 = 56 * (w + 7) ^ 2 + 65) :
    5 ≤ ((Ioo ⌊√(N w : ℝ)⌋₊ ⌈√(N w : ℝ) + 40 * (N w : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter
      (fun d => d ∣ N w)).card := by
  set n := N w with hn
  set P : ℕ := w ^ 4 + 28 * w ^ 3 + 259 * w ^ 2 + 882 * w + 742 with hP
  set e1 : ℕ := w * (w + 8) * (w + 9) * (w + 11) with he1
  set d1 : ℕ := (w + 6) * (w + 5) * (w + 3) * (w + 14) with hd1
  set d2 : ℕ := (w + 5) * (w + 9) * (w + 3) * (w + 11) with hd2
  set d3 : ℕ := (w + 6) * (w + 8) * (w + 3) * (w + 11) with hd3
  set d4 : ℕ := (w + 6) * (w + 8) * (w + 5) * (w + 9) with hd4
  set d5 : ℕ := P + 2 * (w + 7) * z with hd5
  clear_value d5 d4 d3 d2 d1 e1 P n
  -- the four balanced splits
  have hn1 : n = d1 * e1 := by simp only [hn, N, hd1, he1]; ring
  have hn2 : n = d2 * ((w + 6) * (w + 8) * (w * (w + 14))) := by simp only [hn, N, hd2]; ring
  have hn3 : n = d3 * ((w + 5) * (w + 9) * (w * (w + 14))) := by simp only [hn, N, hd3]; ring
  have hn4 : n = d4 * ((w + 3) * (w + 11) * (w * (w + 14))) := by simp only [hn, N, hd4]; ring
  -- the Pell divisor
  have hsq : (2 * (w + 7) * z) ^ 2 + d2 = (15 * (w + 7) ^ 2 + 8) ^ 2 := by
    have : (2 * (w + 7) * z) ^ 2 = 4 * (w + 7) ^ 2 * z ^ 2 := by ring
    rw [this, hz, hd2]; ring
  have hd2pos : 0 < d2 := by rw [hd2]; positivity
  have hlt2 : 2 * (w + 7) * z < 15 * (w + 7) ^ 2 + 8 := by
    have : (2 * (w + 7) * z) ^ 2 < (15 * (w + 7) ^ 2 + 8) ^ 2 := by omega
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have hd2P : d2 = P + 15 * (w + 7) ^ 2 + 8 := by simp only [hd2, hP]; ring
  have hle : 2 * (w + 7) * z ≤ P := by
    have : 15 * (w + 7) ^ 2 + 8 ≤ P := by
      have e : P + 1 = 15 * (w + 7) ^ 2 + 8 + (w ^ 4 + 28 * w ^ 3 + 244 * w ^ 2 + 672 * w) := by
        simp only [hP]; ring
      have : 1 ≤ 672 * w := by omega
      have : 0 ≤ w ^ 4 + 28 * w ^ 3 + 244 * w ^ 2 := Nat.zero_le _
      omega
    omega
  have hn5 : n = d5 * (P - 2 * (w + 7) * z) := by
    zify [hle] at hz ⊢
    simp only [hn, N, hd5, hP]
    push_cast
    linear_combination (4 * ((w : ℤ) + 7) ^ 2) * hz
  -- ordering d1 < d5 < d2 < d3 < d4
  have he1d1 : d1 = e1 + 180 * (w + 7) := by simp only [hd1, he1]; ring
  have hd1P : d1 + 112 = P + 90 * (w + 7) := by simp only [hd1, hP]; ring
  have hz45 : 45 ≤ z := by
    by_contra hc
    have h1 : z ^ 2 ≤ 44 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 37 ^ 2 ≤ (w + 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h15 : d1 < d5 := by
    have : 90 * (w + 7) ≤ 2 * (w + 7) * z :=
      calc 90 * (w + 7) = 2 * (w + 7) * 45 := by ring
        _ ≤ 2 * (w + 7) * z := Nat.mul_le_mul_left _ hz45
    omega
  have h52 : d5 < d2 := by omega
  have h23 : d2 < d3 := by
    have : d3 = d2 + 3 * ((w + 3) * (w + 11)) := by simp only [hd2, hd3]; ring
    have : 0 < (w + 3) * (w + 11) := by positivity
    omega
  have h34 : d3 < d4 := by
    have : d4 = d3 + 12 * ((w + 6) * (w + 8)) := by simp only [hd3, hd4]; ring
    have : 0 < (w + 6) * (w + 8) := by positivity
    omega
  -- lower bound: every d_i exceeds √n
  have hlo1 : n < d1 ^ 2 := by
    rw [hn1, sq]
    have : 0 < d1 := by rw [hd1]; positivity
    exact Nat.mul_lt_mul_of_pos_left (by omega) this
  have hlo : ∀ d, d1 ≤ d → n < d ^ 2 := fun d hd =>
    lt_of_lt_of_le hlo1 (Nat.pow_le_pow_left hd 2)
  -- upper bound: d4 < e1 + 40 (w² + 14 w) ≤ √n + 40 n^{1/4}
  have hd4e1 : d4 + 10 * w ^ 2 + 50 * w = e1 + 40 * (w ^ 2 + 14 * w) + 2160 := by
    simp only [hd4, he1]; ring
  have hd4lt : d4 < e1 + 40 * (w ^ 2 + 14 * w) := by
    have : 30 * 30 ≤ w ^ 2 := by rw [sq]; exact Nat.mul_le_mul hw hw
    omega
  have hs : (e1 : ℝ) ≤ √(n : ℝ) := by
    have h1 : e1 ^ 2 ≤ n := by
      rw [hn1, sq]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : √((e1 : ℝ) ^ 2) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h1)
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hq : ((w ^ 2 + 14 * w : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : (w ^ 2 + 14 * w) ^ 4 ≤ n := by
      have a1 : w ^ 2 + 14 * w ≤ (w + 3) * (w + 11) := by ring_nf; omega
      have a2 : w ^ 2 + 14 * w ≤ (w + 5) * (w + 9) := by ring_nf; omega
      have a3 : w ^ 2 + 14 * w ≤ (w + 6) * (w + 8) := by ring_nf; omega
      have hn' : n = (w * (w + 14)) * ((w + 3) * (w + 11)) * ((w + 5) * (w + 9)) *
          ((w + 6) * (w + 8)) := by simp only [hn, N]; ring
      have a0 : w ^ 2 + 14 * w = w * (w + 14) := by ring
      calc (w ^ 2 + 14 * w) ^ 4
          = (w ^ 2 + 14 * w) * (w ^ 2 + 14 * w) * (w ^ 2 + 14 * w) * (w ^ 2 + 14 * w) := by ring
        _ ≤ (w * (w + 14)) * ((w + 3) * (w + 11)) * ((w + 5) * (w + 9)) *
              ((w + 6) * (w + 8)) := by
            rw [← a0]; gcongr
        _ = n := hn'.symm
    have hpow' : ((w ^ 2 + 14 * w : ℕ) : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hpow
    have h4 : (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc ((w ^ 2 + 14 * w : ℕ) : ℝ)
        = (((w ^ 2 + 14 * w : ℕ) : ℝ) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := by
          rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
      _ ≤ (n : ℝ) ^ ((4 : ℕ) : ℝ)⁻¹ := by
          exact Real.rpow_le_rpow (by positivity) hpow' (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [h4]
  have hhi : ∀ d, d ≤ d4 → (d : ℝ) < √(n : ℝ) + 40 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    intro d hd
    have h1 : d < e1 + 40 * (w ^ 2 + 14 * w) := lt_of_le_of_lt hd hd4lt
    have h2 : (d : ℝ) < (e1 : ℝ) + 40 * ((w ^ 2 + 14 * w : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  -- collect the five divisors
  have hsub : ({d1, d5, d2, d3, d4} : Finset ℕ) ⊆
      {d ∈ Ioo ⌊√(n : ℝ)⌋₊ ⌈√(n : ℝ) + 40 * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ | d ∣ n} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact mem_window _ _ _ ⟨_, hn1⟩ (hlo _ le_rfl) (hhi _ (by omega))
    · exact mem_window _ _ _ ⟨_, hn5⟩ (hlo _ (by omega)) (hhi _ (by omega))
    · exact mem_window _ _ _ ⟨_, hn2⟩ (hlo _ (by omega)) (hhi _ (by omega))
    · exact mem_window _ _ _ ⟨_, hn3⟩ (hlo _ (by omega)) (hhi _ (by omega))
    · exact mem_window _ _ _ ⟨_, hn4⟩ (hlo _ (by omega)) (hhi _ le_rfl)
  have hcard : ({d1, d5, d2, d3, d4} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
  calc 5 = ({d1, d5, d2, d3, d4} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end Rosenfeld4

open Rosenfeld4 in
theorem fiveInWindow : (5 : ℕ) ∈ {K : ℕ | ∃ C : ℝ, 0 < C ∧
    Set.Infinite {n : ℕ | K ≤
      ((Finset.Ioo (Nat.floor (Real.sqrt (n : ℝ)))
        (Nat.ceil (Real.sqrt (n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)))).filter
        (fun d => d ∣ n)).card}} := by
  change ∃ C : ℝ, 0 < C ∧ _
  refine ⟨40, by norm_num, ?_⟩
  refine Set.infinite_of_injective_forall_mem
      (f := fun k => N ((pell k).1 - 7)) ?_ ?_
  · intro a b hab
    have ha := (pell_spec a).2
    have hb := (pell_spec b).2
    have := N_strictMono.injective (show N ((pell a).1 - 7) = N ((pell b).1 - 7) from hab)
    exact pell_strictMono.injective (show (pell a).1 = (pell b).1 by omega)
  · intro k
    obtain ⟨hz, hx⟩ := pell_spec k
    have hx7 : (pell k).1 - 7 + 7 = (pell k).1 := by omega
    have := key ((pell k).1 - 7) (pell k).2 (by omega) (by rw [hx7]; exact hz)
    simpa using this

end ErdosLean.Erdos887
