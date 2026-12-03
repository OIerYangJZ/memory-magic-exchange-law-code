module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

public section

namespace MmxLean.G

open Real Set

/-- paper: prop:sections -/
theorem G2_counterexample :
    let b := π / 2
    let α : ℝ := 1 / 2
    let c : ℝ := 1 / 4
    let δ : ℝ := 1 / 4
    1 / 2 ≤ α ∧ α ≤ 1 ∧ 0 ≤ δ ∧ 0 < b ∧ b - 0 ≤ π / 2 ∧
      AntitoneOn cos (Icc 0 b) ∧ |α * cos 0 - c| ≤ δ ∧ |α * cos b - c| ≤ δ ∧
      ¬ (b - 0) ^ 2 ≤ 8 * δ := by
  dsimp only
  refine ⟨le_rfl, by norm_num, by norm_num, by positivity, by simp,
    antitoneOn_cos.mono (Icc_subset_Icc le_rfl (by linarith only [pi_pos])),
    by norm_num, by norm_num, ?_⟩
  nlinarith only [pi_gt_three, sq_nonneg (π - 3)]

/-- paper: prop:sections -/
theorem G2 {α δ θ₁ θ₂ θn c : ℝ} (hα : 1 / 2 ≤ α) (_hα₁ : α ≤ 1) (_hδ : 0 ≤ δ)
    (hθ : θ₁ < θ₂) (hlen : θ₂ - θ₁ ≤ π / 2)
    (hmono : MonotoneOn (fun x => cos (x - θn)) (Icc θ₁ θ₂) ∨
      AntitoneOn (fun x => cos (x - θn)) (Icc θ₁ θ₂))
    (h₁ : |α * cos (θ₁ - θn) - c| ≤ δ) (h₂ : |α * cos (θ₂ - θn) - c| ≤ δ) :
    let ℓ := θ₂ - θ₁
    ℓ ^ 2 ≤ π ^ 2 * δ ∧ ∀ θ ∈ Icc θ₁ θ₂, |sin (θ - θn)| ≤ ℓ + 4 * δ / ℓ := by
  dsimp only
  have hgap : |cos (θ₂ - θn) - cos (θ₁ - θn)| ≤ 4 * δ := by
    have ha : 0 ≤ α := by linarith only [hα]
    have hdiff : α * |cos (θ₂ - θn) - cos (θ₁ - θn)| ≤ δ + δ := calc
      _ = |(α * cos (θ₂ - θn) - c) - (α * cos (θ₁ - θn) - c)| := by
        rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg ha]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h₂ h₁)
    linarith only [hdiff, mul_le_mul_of_nonneg_right hα (abs_nonneg (cos (θ₂ - θn) - cos (θ₁ - θn)))]
  have hd (x : ℝ) : HasDerivAt (fun u => cos (u - θn)) (-sin (x - θn)) x := by
    simpa using ((hasDerivAt_id x).sub_const θn).cos
  constructor
  · have hprod : 0 ≤ sin (θ₁ - θn) * sin (θ₂ - θn) := by
      have hdw (x : ℝ) (hx : x ∈ Icc θ₁ θ₂) :
          derivWithin (fun u => cos (u - θn)) (Icc θ₁ θ₂) x = -sin (x - θn) :=
        (hd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hθ x hx)
      have hleft := hdw _ (left_mem_Icc.mpr hθ.le)
      have hright := hdw _ (right_mem_Icc.mpr hθ.le)
      rcases hmono with hm | hm
      · exact mul_nonneg_of_nonpos_of_nonpos
          (neg_nonneg.mp (hleft ▸ hm.derivWithin_nonneg))
          (neg_nonneg.mp (hright ▸ hm.derivWithin_nonneg))
      · exact mul_nonneg (neg_nonpos.mp (hleft ▸ hm.derivWithin_nonpos))
          (neg_nonpos.mp (hright ▸ hm.derivWithin_nonpos))
    let m := ((θ₂ - θn) + (θ₁ - θn)) / 2
    let d := (θ₂ - θ₁) / 2
    have hidentity : sin (θ₁ - θn) * sin (θ₂ - θn) = sin m ^ 2 - sin d ^ 2 := by
      rw [show θ₁ - θn = m - d by dsimp [m, d]; ring,
        show θ₂ - θn = m + d by dsimp [m, d]; ring, sin_sub, sin_add]
      nlinarith only [congrArg (fun z : ℝ => sin m ^ 2 * z) (sin_sq_add_cos_sq d),
        congrArg (fun z : ℝ => sin d ^ 2 * z) (sin_sq_add_cos_sq m)]
    have hmid : |sin d| ≤ |sin m| := sq_le_sq.mp (by linarith only [hidentity, hprod])
    have hchord : |cos (θ₂ - θn) - cos (θ₁ - θn)| = 2 * |sin m| * |sin d| := by
      rw [cos_sub_cos, show ((θ₂ - θn) - (θ₁ - θn)) / 2 = d by dsimp [d]; ring,
        abs_mul, abs_mul]
      norm_num [m]
    have hsine : |sin d| ^ 2 ≤ 2 * δ := by
      nlinarith only [hgap, hchord, mul_le_mul_of_nonneg_right hmid (abs_nonneg (sin d))]
    have hd₀ : 0 < d := half_pos (sub_pos.mpr hθ)
    have hd₄ : d ≤ π / 4 := by dsimp [d]; linarith only [hlen]
    have hp₄ : 0 < π / 4 := by positivity
    have hsec := strictConcaveOn_sin_Icc.concaveOn.antitoneOn_slope_gt (left_mem_Icc.mpr pi_pos.le)
      (show d ∈ {x ∈ Icc 0 π | 0 < x} from ⟨⟨hd₀.le, by linarith only [hd₄, pi_pos]⟩, hd₀⟩)
      (show π / 4 ∈ {x ∈ Icc 0 π | 0 < x} from ⟨⟨hp₄.le, by linarith only [pi_pos]⟩, hp₄⟩) hd₄
    simp only [slope_def_field, sin_zero, sub_zero, sin_pi_div_four] at hsec
    have hwidth := pow_le_pow_left₀ (by positivity : 0 ≤ (√2 / 2) * d)
      ((div_le_div_iff₀ hp₄ hd₀).mp hsec) 2
    rw [mul_pow, div_pow, sq_sqrt (by norm_num)] at hwidth
    rw [sq_abs] at hsine
    calc
      (θ₂ - θ₁) ^ 2 = 4 * d ^ 2 := by dsimp [d]; ring
      _ ≤ π ^ 2 / 2 * sin d ^ 2 := by nlinarith only [hwidth]
      _ ≤ π ^ 2 * δ := by nlinarith only [mul_le_mul_of_nonneg_left hsine (sq_nonneg π)]
  · obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope _ _ hθ
      (continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn (fun x _ => hd x)
    have hslope : |sin (u - θn)| ≤ 4 * δ / (θ₂ - θ₁) := by
      rw [← abs_neg (sin (u - θn)), hu', abs_div, abs_of_pos (sub_pos.mpr hθ)]
      exact div_le_div_of_nonneg_right hgap (sub_nonneg.mpr hθ.le)
    intro θ hmem
    have hdist : |(θ - θn) - (u - θn)| ≤ θ₂ - θ₁ := by
      rw [sub_sub_sub_cancel_right, abs_le]
      constructor <;> linarith only [hu.1, hu.2, hmem.1, hmem.2]
    calc
      |sin (θ - θn)| ≤ |sin (θ - θn) - sin (u - θn)| + |sin (u - θn)| := by
        simpa only [sub_zero] using abs_sub_le (sin (θ - θn)) (sin (u - θn)) 0
      _ ≤ _ := add_le_add ((abs_sin_sub_sin_le _ _).trans hdist) hslope

end MmxLean.G
