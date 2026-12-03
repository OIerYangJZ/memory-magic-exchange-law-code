module

public import MmxLean.I.Entropy
public import MmxLean.I.Rate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.I

open Finset
open scoped NNReal

noncomputable section

variable {A W : Type*} [Fintype A] [Fintype W]

def costBall (t : W → ℝ≥0) (k : ℕ) : Finset W :=
  univ.filter fun w => (t w : ℝ) ≤ k

private def discount (s x : ℝ) : ℝ := (2 : ℝ) ^ (-s * x)

private def shortWeight (t : W → ℝ≥0) (s : ℝ) (k : ℕ) (w : W) : ℝ :=
  if (t w : ℝ) ≤ k then discount s (t w) else 0

/-- paper: lem:gibbs -/
private theorem sum_ball_const (t : W → ℝ≥0) (k : ℕ) (c : ℝ) :
    (∑ w, if (t w : ℝ) ≤ k then c else 0) = (costBall t k).card * c := by
  rw [← sum_filter]
  simp [costBall]

omit [Fintype W] in
/-- paper: lem:gibbs -/
private theorem short_nonneg (t : W → ℝ≥0) (s : ℝ) (k : ℕ) (w : W) :
    0 ≤ shortWeight t s k w := by
  unfold shortWeight discount
  split_ifs <;> positivity

/-- paper: lem:gibbs -/
private theorem short_profile (t : W → ℝ≥0) (n : ℕ → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hn₀ : 1 ≤ n 0) (N : ℕ)
    (hn : ∀ k ≤ N, ((costBall t k).card : ℝ) ≤ n k) :
    (∑ w, shortWeight t s N w) + 1 ≤ 2 * profileSum n s N := by
  induction N with
  | zero =>
    have hbase : (∑ w, shortWeight t s 0 w) = ((costBall t 0).card : ℝ) := calc
      _ = ∑ w, if (t w : ℝ) ≤ (0 : ℕ) then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro w _
        simp only [shortWeight, Nat.cast_zero]
        split_ifs with h
        · simp [discount, le_antisymm h (t w).coe_nonneg]
        · rfl
      _ = _ := by rw [sum_ball_const, mul_one]
    simp only [hbase, profileSum, zero_add, sum_range_one, Nat.cast_zero, mul_zero,
      Real.rpow_zero, mul_one]
    linarith only [hn 0 le_rfl, hn₀]
  | succ k ih =>
    have hstep (w : W) : shortWeight t s (k + 1) w ≤ shortWeight t s k w +
        (if (t w : ℝ) ≤ (↑(k + 1 : ℕ) : ℝ) then 2 * discount s (k + 1 : ℕ) else 0) := by
      by_cases hnew : (t w : ℝ) ≤ (↑(k + 1 : ℕ) : ℝ)
      · by_cases hold : (t w : ℝ) ≤ k
        · simp only [shortWeight, ite_eq_left hnew, ite_eq_left hold, le_add_iff_nonneg_right]
          unfold discount
          positivity
        · simp only [shortWeight, ite_eq_left hnew, ite_eq_right hold, zero_add, discount]
          calc
            _ ≤ (2 : ℝ) ^ (1 + -s * (↑(k + 1 : ℕ) : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              push_cast
              linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hold) hs, hs₁]
            _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      · have hold : ¬(t w : ℝ) ≤ k := fun h => hnew (h.trans (by exact_mod_cast Nat.le_succ k))
        simp only [shortWeight, ite_eq_right hnew, ite_eq_right hold, add_zero, le_refl]
    have hadd := sum_le_sum (s := univ) (fun w _ => hstep w)
    rw [sum_add_distrib, sum_ball_const] at hadd
    have hcount := mul_le_mul_of_nonneg_right (hn (k + 1) le_rfl)
      (show 0 ≤ 2 * discount s (k + 1 : ℕ) by unfold discount; positivity)
    have hprev := ih (fun j hj => hn j (hj.trans (Nat.le_succ k)))
    change _ ≤ 2 * (∑ τ ∈ range (k + 1 + 1), n τ * discount s τ)
    rw [sum_range_succ]
    change _ ≤ 2 * (profileSum n s k + n (k + 1) * discount s (k + 1 : ℕ))
    linarith only [hadd, hprev, hcount]

private def givenFirst (p : Law (A × W)) (z : A × W) : ℝ := p.mass z / p.first.mass z.1

private def givenSecond (p : Law (A × W)) (z : A × W) : ℝ := p.mass z / p.second.mass z.2

/-- paper: lem:gibbs -/
private theorem density_moment (p : Law (A × W)) (z : A × W) (s x : ℝ) :
    p.mass z * (2 : ℝ) ^ (informationDensity p z - s * x) =
      givenSecond p z * givenFirst p z * discount s x := by
  rcases (p.mass_nonneg z).eq_or_lt with hz | hp
  · simp [givenFirst, givenSecond, ← hz]
  · have ha := hp.trans_le (p.mass_le_first z)
    have hw := hp.trans_le (p.mass_le_second z)
    rw [show informationDensity p z - s * x = informationDensity p z + (-s * x) by ring,
      Real.rpow_add (by norm_num), informationDensity, Real.rpow_sub (by norm_num),
      Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp,
      Real.rpow_logb (by norm_num) (by norm_num) ha, Real.rpow_logb (by norm_num) (by norm_num) hw]
    unfold givenFirst givenSecond discount
    ring

/-- paper: lem:gibbs -/
private theorem sum_givenFirst (p : Law (A × W)) :
    ∑ z, givenFirst p z = (p.first.support.card : ℝ) := by
  have hrow (a : A) : ∑ w, givenFirst p (a, w) = if 0 < p.first.mass a then 1 else 0 := by
    simp only [givenFirst, ← sum_div, ← p.first_mass]
    rcases (p.first.mass_nonneg a).eq_or_lt with h | h
    · simp [← h]
    · simp [h, h.ne']
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [← sum_filter]
  simp [Law.support]

/-- paper: lem:gibbs -/
private theorem moment_budget (p : Law (A × W)) (t : W → ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    p.expect (fun z => (2 : ℝ) ^ (informationDensity p z - s * (t z.2 : ℝ))) ≤
      (∑ w, shortWeight t s N w) + p.first.support.card * discount s N := by
  have hcut : 0 ≤ discount s N := Real.rpow_nonneg (by norm_num) _
  have hpoint (z : A × W) : p.mass z * (2 : ℝ) ^ (informationDensity p z - s * (t z.2 : ℝ)) ≤
      givenSecond p z * shortWeight t s N z.2 + givenFirst p z * discount s N := by
    rw [density_moment]
    have ha : 0 ≤ givenFirst p z := div_nonneg (p.mass_nonneg z) (p.first.mass_nonneg z.1)
    have hw : 0 ≤ givenSecond p z := div_nonneg (p.mass_nonneg z) (p.second.mass_nonneg z.2)
    by_cases h : (t z.2 : ℝ) ≤ N
    · rw [shortWeight, ite_eq_left h]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ha hcut))
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw
        (div_le_one_of_le₀ (p.mass_le_first z) (p.first.mass_nonneg z.1)))
        (Real.rpow_nonneg (by norm_num) _)
    · rw [shortWeight, ite_eq_right h, mul_zero, zero_add]
      apply mul_le_mul (mul_le_of_le_one_left ha
        (div_le_one_of_le₀ (p.mass_le_second z) (p.second.mass_nonneg z.2)))
        _ (Real.rpow_nonneg (by norm_num) _) ha
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr hs))
  have hlow : ∑ z : A × W, givenSecond p z * shortWeight t s N z.2 ≤
      ∑ w, shortWeight t s N w := by
    rw [Fintype.sum_prod_type_right]
    apply sum_le_sum
    intro w _
    simp only [givenSecond, ← sum_mul, ← sum_div, ← p.second_mass]
    exact mul_le_of_le_one_left (short_nonneg t s N w) (div_self_le_one _)
  have hj := sum_le_sum (s := univ) (fun z _ => hpoint z)
  rw [sum_add_distrib, ← sum_mul, sum_givenFirst] at hj
  exact hj.trans (add_le_add_left hlow _)

/-- paper: lem:gibbs -/
theorem I2_gibbs_nat (p : Law (A × W)) (t : W → ℝ≥0) (n : ℕ → ℝ) (K N : ℕ) {s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hK : p.first.support.card ≤ K)
    (hn₀ : 1 ≤ n 0) (hn : ∀ k ≤ N, ((costBall t k).card : ℝ) ≤ n k)
    (hcut : Real.logb 2 K / s ≤ N) :
    I p ≤ s * p.second.expect (fun w => (t w : ℝ)) + 1 + Real.logb 2 (profileSum n s N) := by
  have htail : (K : ℝ) * discount s N ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp
    · have hpow : (K : ℝ) ≤ (2 : ℝ) ^ (s * N) := by
        apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hKpos)).1
        simpa only [mul_comm s] using (div_le_iff₀ hs).1 hcut
      rw [discount, neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
      exact div_le_one_of_le₀ hpow (Real.rpow_nonneg (by norm_num) _)
  have hsmall := short_profile t n hs.le hs₁ hn₀ N hn
  have hZ : 0 < profileSum n s N := by
    linarith only [hsmall, sum_nonneg (s := univ) (fun w _ => short_nonneg t s N w)]
  have htail' : (p.first.support.card : ℝ) * discount s N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (Real.rpow_nonneg (by norm_num) _)).trans htail
  have hb := (moment_budget p t hs.le N).trans ((add_le_add_right htail' _).trans hsmall)
  have hi := p.expect_le_logb _ hb
  rw [p.expect_sub_mul (informationDensity p) (fun z => (t z.2 : ℝ)) s,
    ← information_eq_expect, p.expect_second (fun w => (t w : ℝ)), Real.logb_mul (by norm_num) hZ.ne',
    Real.logb_self_eq_one (by norm_num)] at hi
  linarith only [hi]

/-- paper: lem:gibbs -/
theorem I2_gibbs (p : Law (A × W)) (t : W → ℝ≥0) (n : ℕ → ℝ) (K : ℕ) (N : ℤ) {s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hK : p.first.support.card ≤ K)
    (hn₀ : 1 ≤ n 0) (hn : ∀ k : ℕ, (k : ℤ) ≤ N → ((costBall t k).card : ℝ) ≤ n k)
    (hcut : Real.logb 2 K / s ≤ N) :
    I p ≤ s * p.second.expect (fun w => (t w : ℝ)) + 1 +
      Real.logb 2 (∑ τ ∈ range (N + 1).toNat, n τ * (2 : ℝ) ^ (-s * (τ : ℝ))) := by
  have hlog : 0 ≤ Real.logb 2 (K : ℝ) := by
    cases K with
    | zero => simp
    | succ k => exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.le_add_left 1 k)
  have hN : 0 ≤ N := by exact_mod_cast (div_nonneg hlog hs.le).trans hcut
  lift N to ℕ using hN with N
  exact I2_gibbs_nat p t n K N hs hs₁ hK hn₀
    (fun k hk => hn k (by exact_mod_cast hk)) (by exact_mod_cast hcut)

end

end MmxLean.I
