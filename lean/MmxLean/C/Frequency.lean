import MmxLean.Basic

namespace MmxLean.C

open MeasureTheory Real Set

noncomputable section

def F {ι : Type*} (Dl Cl φl : ι → ℝ) (i : ι) (x : ℝ) : ℝ :=
  Real.sqrt (Dl i ^ 2 + Cl i ^ 2 * Real.sin (x - φl i) ^ 2)

variable {ι : Type*} {Dl Cl φl : ι → ℝ} {Lo Hi : ℝ}

/-- paper: lem:frequency -/
private theorem frequency_sine_bound {i : ι} {x : ℝ} (hC : 0 ≤ Cl i)
    (hx : F Dl Cl φl i x ≤ Lo) : Cl i * |sin (x - φl i)| ≤ Lo := by
  calc
    _ = √(Cl i ^ 2 * sin (x - φl i) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC, Real.sqrt_sq_eq_abs]
    _ ≤ F Dl Cl φl i x := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    _ ≤ Lo := hx

/-- paper: lem:frequency -/
private theorem frequency_cluster {i : ι} {x y : ℝ} (hC : 0 < Cl i)
    (hx : F Dl Cl φl i x ≤ Lo) (hy : F Dl Cl φl i y ≤ Lo) (hxy : |x - y| ≤ π / 2) :
    dist x y ≤ 4 * Lo / Cl i := by
  have hangle : |sin (x - y)| ≤ |sin (x - φl i)| + |sin (y - φl i)| := calc
    _ = |sin (x - φl i) * cos (y - φl i) - cos (x - φl i) * sin (y - φl i)| := by
      rw [← Real.sin_sub, sub_sub_sub_cancel_right]
    _ ≤ |sin (x - φl i) * cos (y - φl i)| + |cos (x - φl i) * sin (y - φl i)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hcoeff : (1 / 2 : ℝ) ≤ 2 / π :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])
  have hdist := (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (x - y))).trans
    ((Real.mul_abs_le_abs_sin hxy).trans hangle)
  rw [Real.dist_eq, le_div_iff₀ hC]
  linarith only [mul_le_mul_of_nonneg_left hdist hC.le,
    frequency_sine_bound hC.le hx, frequency_sine_bound hC.le hy]

/-- paper: lem:frequency -/
private theorem frequency_separation {i : ι} {x y : ℝ} (hD : 0 ≤ Dl i) (hC : 0 < Cl i)
    (hlevels : 4 * Lo ≤ Hi) (hx : F Dl Cl φl i x ≤ Lo) (hy : Hi ≤ F Dl Cl φl i y) :
    Hi / (2 * Cl i) ≤ dist x y := by
  have hd : Dl i ≤ Lo := calc
    _ = √(Dl i ^ 2) := (Real.sqrt_sq hD).symm
    _ ≤ F Dl Cl φl i x :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ Lo := hx
  have hsin : |sin (y - φl i)| ≤ dist x y + |sin (x - φl i)| := calc
    _ ≤ |sin (y - φl i) - sin (x - φl i)| + |sin (x - φl i)| := by
      simpa only [sub_zero] using abs_sub_le (sin (y - φl i)) (sin (x - φl i)) 0
    _ ≤ _ := by
      apply add_le_add_left
      rw [dist_comm x y, Real.dist_eq]
      simpa only [sub_sub_sub_cancel_right] using Real.abs_sin_sub_sin_le (y - φl i) (x - φl i)
  have hupper : F Dl Cl φl i y ≤ Dl i + Cl i * |sin (y - φl i)| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg hD (mul_nonneg hC.le (abs_nonneg _)), ?_⟩
    rw [add_sq, mul_pow, sq_abs]
    linarith only [mul_nonneg hD (mul_nonneg hC.le (abs_nonneg (sin (y - φl i))))]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mpr
  linarith only [hd, frequency_sine_bound hC.le hx, hy, hupper, hlevels,
    mul_le_mul_of_nonneg_left hsin hC.le]

/-- paper: lem:frequency -/
private theorem frequency_panel [Countable ι] {S : Set ℝ} {a : ℝ}
    (hD : ∀ i, 0 ≤ Dl i) (hC : ∀ i, 0 ≤ Cl i) (hLo : 0 < Lo) (hlevels : 4 * Lo ≤ Hi)
    (hS : S ⊆ Icc a (a + π / 2)) (lab : ℝ → ι)
    (hdata : ∀ x ∈ S, F Dl Cl φl (lab x) x ≤ Lo ∧
      (∀ i, F Dl Cl φl i x < Hi → i = lab x) ∧ Hi ^ 2 - Lo ^ 2 ≤ Cl (lab x) ^ 2) :
    volume S ≤ ENNReal.ofReal (64 * Lo / Hi) := by
  classical
  let Active := {i : ι // ∃ x ∈ S, lab x = i}
  choose p hpS hplab using fun i : Active => i.property
  have hp (i : Active) : F Dl Cl φl i.val (p i) ≤ Lo ∧
      (∀ j, F Dl Cl φl j (p i) < Hi → j = i.val) ∧ Hi ^ 2 - Lo ^ 2 ≤ Cl i.val ^ 2 := by
    simpa only [hplab i] using hdata (p i) (hpS i)
  have hHi : 0 < Hi := by linarith only [hLo, hlevels]
  have hwidth (i : Active) : Hi / 2 ≤ Cl i.val := by
    have hsq : Lo ^ 2 ≤ (Hi / 2) ^ 2 := by
      apply pow_le_pow_left₀ hLo.le _ 2
      linarith only [hlevels, hLo]
    apply le_of_sq_le_sq _ (hC i.val)
    nlinarith only [(hp i).2.2, hsq, sq_nonneg Hi]
  have hpos (i : Active) : 0 < Cl i.val := by linarith only [hHi, hwidth i]
  let r (i : Active) := Hi / (4 * Cl i.val)
  let big (i : Active) := Metric.ball (p i) (r i)
  let small (i : Active) := Metric.closedBall (p i) (4 * Lo / Cl i.val)
  have hr (i : Active) : r i ≤ 1 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (hpos i))).mpr
    linarith only [hwidth i, hHi]
  have hsep (i j : Active) (hij : i ≠ j) : 2 * r i ≤ dist (p i) (p j) := by
    have hhigh : Hi ≤ F Dl Cl φl i.val (p j) := by
      by_contra! h
      exact hij (Subtype.ext ((hp j).2.1 i.val h))
    calc
      2 * r i = Hi / (2 * Cl i.val) := by
        dsimp [r]
        field_simp
        ring
      _ ≤ _ := frequency_separation (hD _) (hpos i) hlevels (hp i).1 hhigh
  have hdisj : Pairwise (fun i j => Disjoint (big i) (big j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hji := hsep j i hij.symm
    rw [dist_comm (p j) (p i)] at hji
    linarith only [hsep i j hij, hji]
  have hcover : S ⊆ ⋃ i, small i := by
    intro x hx
    let i : Active := ⟨lab x, x, hx, rfl⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hxy : |x - p i| ≤ π / 2 := by
      rw [abs_sub_le_iff]
      obtain ⟨hx₁, hx₂⟩ := hS hx
      obtain ⟨hp₁, hp₂⟩ := hS (hpS i)
      constructor <;> linarith
    exact frequency_cluster (hpos i) (hdata x hx).1 (hp i).1 hxy
  have hbig : volume (⋃ i, big i) ≤ ENNReal.ofReal 4 := by
    have hsub : (⋃ i, big i) ⊆ Icc (a - 1) (a + π / 2 + 1) := by
      apply iUnion_subset
      intro i x hx
      have habs : |x - p i| < r i := by simpa only [big, Metric.mem_ball, Real.dist_eq] using hx
      obtain ⟨h₁, h₂⟩ := abs_lt.mp habs
      obtain ⟨hp₁, hp₂⟩ := hS (hpS i)
      exact ⟨by linarith only [h₁, hp₁, hr i], by linarith only [h₂, hp₂, hr i]⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith only [Real.pi_lt_four])
  let s := 16 * Lo / Hi
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hscale (i : Active) : volume (small i) = ENNReal.ofReal s * volume (big i) := by
    simp only [small, big, Real.volume_closedBall, Real.volume_ball]
    rw [← ENNReal.ofReal_mul hs]
    apply congrArg ENNReal.ofReal
    dsimp [s, r]
    field_simp [hHi.ne', (hpos i).ne']
    ring
  calc
    volume S ≤ volume (⋃ i, small i) := measure_mono hcover
    _ ≤ ∑' i, volume (small i) := measure_iUnion_le small
    _ = ENNReal.ofReal s * volume (⋃ i, big i) := by
      simp_rw [hscale]
      rw [ENNReal.tsum_mul_left, measure_iUnion hdisj (fun _ => Metric.isOpen_ball.measurableSet)]
    _ ≤ ENNReal.ofReal s * ENNReal.ofReal 4 := by gcongr
    _ = ENNReal.ofReal (64 * Lo / Hi) := by
      rw [← ENNReal.ofReal_mul hs]
      apply congrArg ENNReal.ofReal
      dsimp [s]
      ring

/-- paper: lem:frequency -/
theorem C6 {ι : Type*} [Finite ι] (Dl Cl φl : ι → ℝ)
    (hD : ∀ i, 0 ≤ Dl i) (hC : ∀ i, 0 ≤ Cl i) {Lo Hi : ℝ}
    (hLo : 0 < Lo) (hLoHi : Lo < Hi) (hratio : Lo / Hi < 1 / 100)
    {E : Set ℝ} (hE : E ⊆ Icc 0 (2 * π)) (_hmeas : MeasurableSet E) (lab : ℝ → ι)
    (hdata : ∀ x ∈ E, F Dl Cl φl (lab x) x ≤ Lo ∧
      (∀ i, F Dl Cl φl i x < Hi → i = lab x) ∧ Hi ^ 2 - Lo ^ 2 ≤ Cl (lab x) ^ 2) :
    volume E ≤ ENNReal.ofReal (256 * Lo / Hi) := by
  have hHi := hLo.trans hLoHi
  have hlevels : 4 * Lo ≤ Hi := by linarith only [(div_lt_iff₀ hHi).mp hratio, hLo]
  let panel (j : ℕ) := E ∩ Icc ((j : ℝ) * (π / 2)) ((j : ℝ) * (π / 2) + π / 2)
  have hcover : E ⊆ ⋃ j ∈ Finset.range 4, panel j := by
    intro x hx
    obtain ⟨hx₀, hx₂⟩ := hE hx
    apply mem_iUnion₂.mpr
    by_cases h₁ : x ≤ π / 2
    · refine ⟨0, by decide, hx, ?_, ?_⟩ <;> norm_num <;> linarith
    by_cases h₂ : x ≤ π
    · refine ⟨1, by decide, hx, ?_, ?_⟩ <;> norm_num <;> linarith
    by_cases h₃ : x ≤ 3 * π / 2
    · refine ⟨2, by decide, hx, ?_, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨3, by decide, hx, ?_, ?_⟩ <;> norm_num <;> linarith
  have hpanel (j : ℕ) : volume (panel j) ≤ ENNReal.ofReal (64 * Lo / Hi) :=
    frequency_panel (a := (j : ℝ) * (π / 2)) hD hC hLo hlevels
      (fun _ hx => hx.2) lab (fun x hx => hdata x hx.1)
  calc
    volume E ≤ volume (⋃ j ∈ Finset.range 4, panel j) := measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range 4, volume (panel j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range 4, ENNReal.ofReal (64 * Lo / Hi) :=
      Finset.sum_le_sum (fun j _ => hpanel j)
    _ = ENNReal.ofReal (256 * Lo / Hi) := by
      rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      apply congrArg ENNReal.ofReal
      norm_num
      ring

end

end MmxLean.C
