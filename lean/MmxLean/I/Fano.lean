module

public import MmxLean.I.Entropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.I

open Finset
open scoped Classical NNReal

noncomputable section

variable {A W : Type*} [Fintype A] [Fintype W]

def h₂ (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

def errorSet (g : W → A) : Finset (A × W) := univ.filter fun z => z.1 ≠ g z.2

def errorProb (p : Law (A × W)) (g : W → A) : ℝ := ∑ z ∈ errorSet g, p.mass z

/-- paper: Fano -/
private theorem correct_mass (p : Law (A × W)) (g : W → A) :
    ∑ z ∈ (errorSet g)ᶜ, p.mass z = 1 - errorProb p g := by
  have h := sum_add_sum_compl (errorSet g) p.mass
  rw [p.sum_mass] at h
  unfold errorProb
  linarith only [h]

/-- paper: Fano -/
private theorem errorProb_mem (p : Law (A × W)) (g : W → A) :
    errorProb p g ∈ Set.Icc 0 1 := by
  refine ⟨sum_nonneg (fun z _ => p.mass_nonneg z), ?_⟩
  have h := sum_nonneg (s := (errorSet g)ᶜ) (fun z _ => p.mass_nonneg z)
  linarith only [h, correct_mass p g]

/-- paper: Fano -/
private theorem error_expect (p : Law (A × W)) (g : W → A) (x y : ℝ) :
    p.expect (fun z => if z ∈ errorSet g then x else y) =
      errorProb p g * x + (1 - errorProb p g) * y := by
  rw [Law.expect, ← sum_add_sum_compl (errorSet g), ← correct_mass p g, errorProb,
    sum_mul, sum_mul]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun z hz => by simp [hz]
  · exact sum_congr rfl fun z hz => by simp [mem_compl.mp hz]

/-- paper: Fano -/
private theorem condH_le_crossEntropy (p : Law (A × W)) (q : A × W → ℝ)
    (hq : ∀ z, 0 ≤ q z) (hpos : ∀ z, 0 < p.mass z → 0 < q z)
    (htotal : ∀ w, ∑ a, q (a, w) = 1) :
    condH p ≤ p.expect (fun z => -Real.logb 2 (q z)) := by
  let f (z : A × W) := (Real.logb 2 (p.second.mass z.2) - Real.logb 2 (p.mass z)) +
    Real.logb 2 (q z)
  have hpoint (z : A × W) : p.mass z * (2 : ℝ) ^ f z ≤ p.second.mass z.2 * q z := by
    rcases (p.mass_nonneg z).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
      exact mul_nonneg (p.second.mass_nonneg _) (hq _)
    · have hw := hp.trans_le (p.mass_le_second z)
      dsimp only [f]
      rw [Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hw, Real.rpow_logb (by norm_num) (by norm_num) hp,
        Real.rpow_logb (by norm_num) (by norm_num) (hpos z hp)]
      simp [field]
  have hnorm : (∑ z : A × W, p.second.mass z.2 * q z) = 1 := by
    simp only [Fintype.sum_prod_type_right, ← mul_sum, htotal, mul_one, p.second.sum_mass]
  have hb := p.expect_le_logb f ((sum_le_sum (s := univ) (fun z _ => hpoint z)).trans_eq hnorm)
  have he : p.expect f = condH p - p.expect (fun z => -Real.logb 2 (q z)) := by
    simp only [Law.expect, f, condH, mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, sub_neg_eq_add]
  rw [he, Real.logb_one] at hb
  linarith only [hb]

/-- paper: Fano -/
private theorem exact_condH (p : Law (A × W)) (g : W → A) {K : ℕ}
    (hcard : Fintype.card A = K) (hK : 2 ≤ K) :
    condH p ≤ h₂ (errorProb p g) + errorProb p g * Real.logb 2 ((K : ℝ) - 1) := by
  let e := errorProb p g
  let r := (K : ℝ) - 1
  have hr : 0 < r := by
    have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp [r]
    linarith
  have he := errorProb_mem p g
  let q (z : A × W) := if z ∈ errorSet g then e / r else 1 - e
  have hq (z : A × W) : 0 ≤ q z := by
    dsimp only [q]
    split_ifs
    · exact div_nonneg he.1 hr.le
    · exact sub_nonneg.mpr he.2
  have hpos (z : A × W) (hz : 0 < p.mass z) : 0 < q z := by
    dsimp only [q]
    split_ifs with h
    · exact div_pos (hz.trans_le (single_le_sum (fun i _ => p.mass_nonneg i) h)) hr
    · rw [show 1 - e = ∑ i ∈ (errorSet g)ᶜ, p.mass i from (correct_mass p g).symm]
      exact hz.trans_le (single_le_sum (fun i _ => p.mass_nonneg i) (mem_compl.mpr h))
  have htotal (w : W) : ∑ a, q (a, w) = 1 := by
    have hoff (a : A) (ha : a ∈ univ.erase (g w)) : q (a, w) = e / r := by
      simp [q, errorSet, (mem_erase.mp ha).1]
    have hon : q (g w, w) = 1 - e := by simp [q, errorSet]
    rw [← sum_erase_add univ (fun a => q (a, w)) (mem_univ (g w)), sum_congr rfl hoff, hon]
    simp only [sum_const, nsmul_eq_mul, cast_card_erase_of_mem (mem_univ _), card_univ, hcard]
    change r * (e / r) + (1 - e) = 1
    field_simp
    ring
  have hc := condH_le_crossEntropy p q hq hpos htotal
  have hcross : p.expect (fun z => -Real.logb 2 (q z)) =
      e * (-Real.logb 2 (e / r)) + (1 - e) * (-Real.logb 2 (1 - e)) := calc
    _ = p.expect (fun z => if z ∈ errorSet g then -Real.logb 2 (e / r)
          else -Real.logb 2 (1 - e)) := by
      congr 1
      funext z
      by_cases h : z ∈ errorSet g <;> simp [q, h]
    _ = _ := error_expect p g _ _
  have herr : e * (-Real.logb 2 (e / r)) = e * (-Real.logb 2 e + Real.logb 2 r) := by
    by_cases hz : e = 0
    · simp [hz]
    · rw [Real.logb_div hz hr.ne']
      ring
  have hbin : h₂ e = e * (-Real.logb 2 e) + (1 - e) * (-Real.logb 2 (1 - e)) := by
    simp only [h₂, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.logb]
    ring
  change condH p ≤ h₂ e + e * Real.logb 2 r
  rw [hcross, herr] at hc
  rw [hbin]
  linarith only [hc]

/-- paper: Fano -/
theorem I3_fano_counterexample :
    ∃ (p : Law (Fin 2 × Unit)) (g : Unit → Fin 2),
      errorProb p g = 1 / 2 ∧ errorProb p g ≤ 1 ∧
      ¬ (condH p ≤ h₂ 1 + 1 * Real.logb 2 ((2 : ℝ) - 1)) ∧
      ¬ (H p.first - h₂ 1 - 1 * Real.logb 2 ((2 : ℝ) - 1) ≤ I p) := by
  let p : Law (Fin 2 × Unit) := {
    weight := fun _ => (2 : ℝ≥0)⁻¹
    total := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] }
  let g : Unit → Fin 2 := fun _ => 0
  have hm (z) : p.mass z = 1 / 2 := by norm_num [p, Law.mass]
  have hw (w) : p.second.mass w = 1 := by
    rw [Law.second_mass, Fin.sum_univ_two, hm, hm]
    norm_num
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  have hc : condH p = 1 := by
    simp only [condH, Law.expect, hw, hm, Real.logb_one, hlog, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fintype.sum_unique]
    norm_num
  refine ⟨p, g, ?_, (errorProb_mem p g).2, ?_, ?_⟩
  · simp only [errorProb, errorSet, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_unique, hm, g]
    norm_num
  · norm_num [hc, h₂]
  · norm_num [I, hc, h₂]

/-- paper: Fano -/
theorem I3_fano_exact (p : Law (A × W)) (g : W → A) {K : ℕ}
    (hcard : Fintype.card A = K) (hK : 2 ≤ K) :
    let e := errorProb p g
    condH p ≤ h₂ e + e * Real.logb 2 ((K : ℝ) - 1) ∧
      H p.first - h₂ e - e * Real.logb 2 ((K : ℝ) - 1) ≤ I p := by
  dsimp only
  have h := exact_condH p g hcard hK
  exact ⟨h, by rw [I]; linarith only [h]⟩

/-- paper: Fano -/
private theorem fano_bound_eq (K : ℕ) (x : ℝ) :
    h₂ x + x * Real.logb 2 ((K : ℝ) - 1) = Real.qaryEntropy K x / Real.log 2 := by
  simp only [h₂, Real.logb, Real.qaryEntropy.eq_def, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  ring

/-- paper: Fano -/
theorem I3_fano_clipped (p : Law (A × W)) (g : W → A) {K : ℕ}
    (hcard : Fintype.card A = K) (hK : 2 ≤ K) {δ : ℝ} (herr : errorProb p g ≤ δ) :
    let u := min δ (1 - 1 / (K : ℝ))
    condH p ≤ h₂ u + u * Real.logb 2 ((K : ℝ) - 1) ∧
      H p.first - h₂ u - u * Real.logb 2 ((K : ℝ) - 1) ≤ I p := by
  let e := errorProb p g
  let peak := 1 - 1 / (K : ℝ)
  let u := min δ peak
  have he : e ∈ Set.Icc 0 1 := errorProb_mem p g
  have hpeak : peak ≤ 1 := sub_le_self _ (by positivity)
  have hmono : Real.qaryEntropy K e ≤ Real.qaryEntropy K u := by
    by_cases h : e ≤ peak
    · have heu : e ≤ u := le_min herr h
      exact (Real.qaryEntropy_strictMonoOn hK).monotoneOn ⟨he.1, h⟩
        ⟨he.1.trans heu, min_le_right ..⟩ heu
    · have hge := le_of_not_ge h
      have hu : u = peak := min_eq_right (hge.trans herr)
      rw [hu]
      exact (Real.qaryEntropy_strictAntiOn hK).antitoneOn ⟨le_rfl, hpeak⟩ ⟨hge, he.2⟩ hge
  have h : condH p ≤ h₂ u + u * Real.logb 2 ((K : ℝ) - 1) := by
    refine (exact_condH p g hcard hK).trans ?_
    rw [fano_bound_eq, fano_bound_eq]
    exact div_le_div_of_nonneg_right hmono (Real.log_pos (by norm_num)).le
  exact ⟨h, by change H p.first - h₂ u - u * _ ≤ H p.first - condH p; linarith only [h]⟩

/-- paper: Fano -/
theorem I3_fano (p : Law (A × W)) (g : W → A) {K : ℕ}
    (hcard : Fintype.card A = K) (hK : 2 ≤ K) {δ : ℝ}
    (herr : errorProb p g ≤ δ) (hδ : δ ≤ 1 - 1 / (K : ℝ)) :
    condH p ≤ h₂ δ + δ * Real.logb 2 ((K : ℝ) - 1) ∧
      H p.first - h₂ δ - δ * Real.logb 2 ((K : ℝ) - 1) ≤ I p := by
  simpa only [min_eq_left hδ] using I3_fano_clipped p g hcard hK herr

end

end MmxLean.I
