module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith

public section

namespace MmxLean.G

open Finset Real Set

/-- paper: thm:profile -/
theorem G6_counterexample :
    let X : ℕ → ℝ := fun t => 2 ^ t
    let g : ℝ → ℝ := fun _ => 0
    ContinuousOn g (Icc 0 0) ∧
      (∀ η ∈ Ioo (0 : ℝ) 0, ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀,
        logb 2 (X t) ≤ (g η + ε) * t) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, logb 2 (X t) ≤ (g 0 + ε) * t) := by
  dsimp only
  refine ⟨continuousOn_const, fun η hη => (lt_asymm hη.1 hη.2).elim, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := h (1 / 2) (by norm_num)
  have hb := hn (n + 1) (Nat.le_succ n)
  rw [logb_pow, logb_self_eq_one (by norm_num)] at hb
  push_cast at hb
  linarith only [hb, Nat.cast_nonneg (α := ℝ) n]

/-- paper: thm:profile -/
theorem G6 {η₀ ηStar : ℝ} (hη : η₀ < ηStar) (X : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc η₀ ηStar))
    (hX : ∀ η ∈ Ioo η₀ ηStar, ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀,
      logb 2 (X t) ≤ (g η + ε) * t) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, logb 2 (X t) ≤ (g ηStar + ε) * t := by
  intro ε hε
  obtain ⟨r, hr, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hg ηStar (right_mem_Icc.mpr hη.le)) (ε / 2) (half_pos hε)
  obtain ⟨η, hleft, hright⟩ := exists_between (max_lt hη (sub_lt_self ηStar hr))
  have h₀ : η₀ < η := (le_max_left _ _).trans_lt hleft
  have hnear : dist η ηStar < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hright)]
    linarith only [(le_max_right _ _).trans_lt hleft]
  have hval := hclose ⟨h₀.le, hright.le⟩ hnear
  rw [Real.dist_eq] at hval
  have hcoeff : g η + ε / 2 ≤ g ηStar + ε := by linarith only [(abs_lt.mp hval).2]
  obtain ⟨t₀, ht₀⟩ := hX η ⟨h₀, hright⟩ (ε / 2) (half_pos hε)
  exact ⟨t₀, fun t ht => (ht₀ t ht).trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg t))⟩

/-- paper: thm:frequency -/
theorem G6_sum (Y Z : ℕ → ℝ) {f : ℝ} (hf : 0 ≤ f)
    (hY : ∀ t, Y t ≤ ∑ i ∈ range (t + 1), Z i)
    (hZ : ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, Z t ≤ (2 : ℝ) ^ ((f + ε) * t)) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, Y t ≤ (2 : ℝ) ^ ((f + ε) * t) := by
  intro ε hε
  obtain ⟨n, hn⟩ := hZ (ε / 2) (half_pos hε)
  let a : ℝ := 2 ^ (ε / 2)
  let b : ℝ := 2 ^ (f + ε / 2)
  have ha : 1 < a := one_lt_rpow one_lt_two (half_pos hε)
  have hb : 1 < b := one_lt_rpow one_lt_two (by linarith only [hf, hε])
  have hb₀ : 0 ≤ b := zero_le_one.trans hb.le
  let K := 1 + ∑ i ∈ range n, |Z i|
  have hK : 1 ≤ K := le_add_of_nonneg_right (sum_nonneg fun i _ => abs_nonneg (Z i))
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hmajor (i : ℕ) : Z i ≤ K * b ^ i := by
    by_cases hi : n ≤ i
    · have hz := hn i hi
      rw [rpow_mul_natCast (by norm_num)] at hz
      exact hz.trans (le_mul_of_one_le_left (pow_nonneg hb₀ i) hK)
    · have hs : |Z i| ≤ ∑ j ∈ range n, |Z j| :=
        single_le_sum (fun j _ => abs_nonneg (Z j)) (mem_range.mpr (lt_of_not_ge hi))
      have hZi : Z i ≤ K := by dsimp [K]; linarith only [le_abs_self (Z i), hs]
      exact hZi.trans (le_mul_of_one_le_right hK₀ (one_le_pow₀ hb.le))
  have hab : a * b = (2 : ℝ) ^ (f + ε) := by
    dsimp [a, b]
    rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  obtain ⟨t₀, ht₀⟩ := pow_unbounded_of_one_lt (K * b / (b - 1)) ha
  refine ⟨t₀, fun t ht => ?_⟩
  calc
    Y t ≤ ∑ i ∈ range (t + 1), Z i := hY t
    _ ≤ ∑ i ∈ range (t + 1), K * b ^ i := sum_le_sum fun i _ => hmajor i
    _ = K * ((b ^ (t + 1) - 1) / (b - 1)) := by rw [← mul_sum, geom_sum_eq hb.ne']
    _ ≤ K * (b ^ (t + 1) / (b - 1)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hb.le)) hK₀
    _ = (K * b / (b - 1)) * b ^ t := by rw [pow_succ]; ring
    _ ≤ a ^ t * b ^ t := mul_le_mul_of_nonneg_right
      (ht₀.le.trans (pow_le_pow_right₀ ha.le ht)) (pow_nonneg hb₀ t)
    _ = (2 : ℝ) ^ ((f + ε) * t) := by rw [← mul_pow, hab, rpow_mul_natCast (by norm_num)]

/-- paper: thm:profile -/
theorem G7 {N A ξ s a η T : ℝ} (hN : 0 < N) (hA : A = 4 * a)
    (hξ : ξ = 4 * η) (hs : s = 4 * T) :
    let R := N ^ (1 / 4 : ℝ)
    R ^ (A - ξ + s / 4) = N ^ (a - η + T / 4) := by
  dsimp only
  rw [← rpow_mul hN.le, hA, hξ, hs]
  congr 1
  ring

end MmxLean.G
