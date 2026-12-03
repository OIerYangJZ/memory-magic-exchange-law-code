module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MmxLean.B

noncomputable def Dk (u v κ : ℝ) : ℝ :=
  min (max (u - κ) 0 / 4) (max (v - κ) 0 / 2)

/-- paper: prop:long -/
theorem B6a_antitone (u v : ℝ) {κ κ' : ℝ} (hκ : κ ≤ κ') :
    Dk u v κ' ≤ Dk u v κ := by
  have hpart (x : ℝ) : max (x - κ') 0 ≤ max (x - κ) 0 :=
    max_le_max_right 0 (sub_le_sub_left hκ x)
  unfold Dk
  exact min_le_min (div_le_div_of_nonneg_right (hpart u) (by norm_num))
    (div_le_div_of_nonneg_right (hpart v) (by norm_num))

/-- paper: prop:long -/
theorem B6a_lower_counterexample :
    ¬ ∀ u v κ κ' : ℝ, Dk u v κ - (κ' - κ) / 2 ≤ Dk u v κ' := by
  intro h
  have hbad := h 0 0 1 0
  norm_num [Dk] at hbad

/-- paper: prop:long -/
theorem B6a_lower (u v : ℝ) {κ κ' : ℝ} (hκ : κ ≤ κ') :
    Dk u v κ - (κ' - κ) / 2 ≤ Dk u v κ' := by
  have hdrop (x : ℝ) : max (x - κ) 0 ≤ max (x - κ') 0 + (κ' - κ) := by
    apply max_le
    · linarith only [le_max_left (x - κ') (0 : ℝ)]
    · linarith only [le_max_right (x - κ') (0 : ℝ), hκ]
  unfold Dk
  rw [← min_sub_sub_right]
  exact min_le_min (by linarith only [hdrop u, hκ]) (by linarith only [hdrop v])

/-- paper: prop:long -/
theorem B6b {u v κ : ℝ} (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    min (u / 4) (v / 2) ≤ Dk u v κ + κ / 2 := by
  have hzero : Dk u v 0 = min (u / 4) (v / 2) := by
    simp only [Dk, sub_zero, max_eq_left (hv.trans hvu), max_eq_left hv]
  have h := B6a_lower u v hκ
  rw [hzero, sub_zero] at h
  linarith only [h]

noncomputable def kb (b₀ b : ℝ) : ℝ := (2 / 3) * max (b - b₀) 0

noncomputable def Z (u v b₀ b : ℝ) : ℝ := 2 * kb b₀ b + Dk u v (kb b₀ b)

/-- paper: prop:long -/
theorem B6c_growth (u v : ℝ) {b₀ b b' : ℝ} (hlo : b₀ ≤ b) (hbb' : b ≤ b') :
    b' - b ≤ Z u v b₀ b' - Z u v b₀ b := by
  have hk : kb b₀ b' - kb b₀ b = (2 / 3) * (b' - b) := by
    simp only [kb, max_eq_left (sub_nonneg.mpr (hlo.trans hbb')), max_eq_left (sub_nonneg.mpr hlo)]
    ring
  have hmono : kb b₀ b ≤ kb b₀ b' := by linarith only [hk, hbb']
  unfold Z
  linarith only [B6a_lower u v hmono, hk]

/-- paper: prop:long -/
theorem B6c_constant (u v : ℝ) {b₀ b : ℝ} (hb : b ≤ b₀) :
    Z u v b₀ b = Z u v b₀ b₀ := by
  simp [Z, kb, max_eq_right (sub_nonpos.mpr hb)]

/-- paper: prop:long -/
theorem B6d (Z : ℝ → ℝ) {η a a' hh : ℝ}
    (ha' : η - a' ≤ η - a + hh) (ha : η - a ≤ Z η - Z a) :
    η - a' + Z a + 4 * hh ≤ Z η + 5 * hh := by
  linarith only [ha', ha]

end MmxLean.B
