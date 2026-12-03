module

public import MmxLean.A.Counts
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace MmxLean.A

open Finset

abbrev Monomial := ℕ × ℕ × ℕ × ℕ

def totalDegree (m : Monomial) : ℕ := m.1 + m.2.1 + m.2.2.1 + m.2.2.2

def Mon (D : ℕ) : Finset Monomial :=
  ((range (D + 1)) ×ˢ ((range 2) ×ˢ ((range (D + 1)) ×ˢ (range (D + 1))))).filter
    (fun m => totalDegree m ≤ D)

/-- paper: sec:aux -/
theorem mem_Mon {D : ℕ} {m : Monomial} :
    m ∈ Mon D ↔ m.2.1 ≤ 1 ∧ totalDegree m ≤ D := by
  rw [Mon, mem_filter]
  simp only [mem_product, mem_range, totalDegree]
  omega

/-- paper: sec:aux -/
private theorem sum_successors (n : ℕ) :
    ∑ t ∈ range n, (t + 1) = (n + 1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) 1]
    simp [add_comm]

/-- paper: sec:aux -/
private theorem card_fixed_j (D d j : ℕ) (hd : d ≤ D) (hj : j ≤ 1) :
    (((Mon D).filter fun m => totalDegree m = d).filter fun m => m.2.1 = j).card =
      (d + 1 - j + 1).choose 2 := by
  let rows := (range (d + 1 - j)).sigma (fun t => range (t + 1))
  calc
    _ = rows.card := by
      apply card_nbij' (fun m => (⟨m.1 + m.2.2.1, m.1⟩ : Σ _ : ℕ, ℕ))
        (fun p => (p.2, j, p.1 - p.2, d - j - p.1))
      · rintro ⟨i, b, k, l⟩ hm
        simp only [mem_coe, mem_filter, mem_Mon] at hm
        simp only [totalDegree] at hm
        simp only [mem_coe, rows, mem_sigma, mem_range]
        omega
      · rintro ⟨t, i⟩ hp
        simp only [mem_coe, rows, mem_sigma, mem_range] at hp
        simp only [mem_coe, mem_filter, mem_Mon]
        simp only [totalDegree, and_true]
        omega
      · rintro ⟨i, b, k, l⟩ hm
        simp only [mem_coe, mem_filter, mem_Mon] at hm
        simp only [totalDegree] at hm
        simp only [Prod.mk.injEq, true_and]
        omega
      · rintro ⟨t, i⟩ hp
        simp only [mem_coe, rows, mem_sigma, mem_range] at hp
        change (⟨i + (t - i), i⟩ : Σ _ : ℕ, ℕ) = ⟨t, i⟩
        rw [show i + (t - i) = t by omega]
    _ = _ := by simp [rows, sum_successors]

/-- paper: sec:aux -/
private theorem j_in_range {D d : ℕ} :
    ∀ m ∈ (Mon D).filter (fun m => totalDegree m = d), m.2.1 ∈ range 2 := by
  intro m hm
  exact mem_range.mpr (Nat.lt_succ_of_le (mem_Mon.mp (mem_filter.mp hm).1).1)

/-- paper: sec:aux -/
private theorem card_degree_fiber (D d : ℕ) (hd : d ≤ D) :
    ((Mon D).filter fun m => totalDegree m = d).card = (d + 1) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun m : Monomial => m.2.1) (j_in_range (D := D) (d := d))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [card_fixed_j D d 0 hd (by decide), card_fixed_j D d 1 hd (by decide)]
  simpa using choose_two_sum d

/-- paper: sec:aux -/
theorem mon_degree_card (d : ℕ) :
    ((Mon d).filter fun m => totalDegree m = d).card = (d + 1) ^ 2 :=
  card_degree_fiber d d le_rfl

/-- paper: sec:aux -/
private theorem degree_in_range (D : ℕ) : ∀ m ∈ Mon D, totalDegree m ∈ range (D + 1) :=
  fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Mon.mp hm).2)

/-- paper: sec:aux -/
theorem mon_card (D : ℕ) : (Mon D).card = h D := by
  rw [card_eq_sum_card_fiberwise (degree_in_range D)]
  exact sum_congr rfl fun d hd => card_degree_fiber D d (Nat.le_of_lt_succ (mem_range.mp hd))

/-- paper: sec:aux -/
private theorem degree_sum_j (D d : ℕ) (hd : d ≤ D) :
    ∑ m ∈ (Mon D).filter (fun m => totalDegree m = d), m.2.1 = (d + 1).choose 2 := by
  have hj := sum_fiberwise_of_maps_to' (j_in_range (D := D) (d := d)) (fun j => j)
  simp only [sum_range_succ, sum_range_zero, sum_const, nsmul_eq_mul, mul_zero, zero_add,
    mul_one] at hj
  rw [← hj, card_fixed_j D d 1 hd (by decide)]
  simp

/-- paper: sec:aux -/
theorem mon_sum_j (D : ℕ) : ∑ m ∈ Mon D, m.2.1 = I D := by
  rw [← sum_fiberwise_of_maps_to (degree_in_range D)]
  calc
    _ = ∑ d ∈ range (D + 1), (d + 1).choose 2 :=
      sum_congr rfl fun d hd => degree_sum_j D d (Nat.le_of_lt_succ (mem_range.mp hd))
    _ = I D := by
      induction D with
      | zero => decide
      | succ D ih =>
        rw [sum_range_succ, ih]
        change (D + 2).choose 3 + (D + 2).choose 2 = _
        rw [add_comm]
        rfl

/-- paper: sec:aux -/
theorem mon_sum_degree (D : ℕ) : ∑ m ∈ Mon D, totalDegree m = S D := by
  have hsum := sum_fiberwise_of_maps_to' (degree_in_range D) (fun d => d)
  rw [← hsum]
  apply sum_congr rfl
  intro d hd
  simp [card_degree_fiber D d (Nat.le_of_lt_succ (mem_range.mp hd)), mul_comm]

private def rotate (m : Monomial) : Monomial := (m.2.2.1, m.2.1, m.2.2.2, m.1)

/-- paper: sec:aux -/
private theorem sum_rotate (D : ℕ) (f : Monomial → ℕ) :
    ∑ m ∈ Mon D, f m = ∑ m ∈ Mon D, f (rotate m) := by
  have hr : ∀ m ∈ Mon D, rotate m ∈ Mon D := by
    intro m hm
    rw [mem_Mon] at hm ⊢
    simp only [rotate, totalDegree] at hm ⊢
    omega
  exact sum_nbij' (fun m => rotate (rotate m)) rotate (fun m hm => hr _ (hr m hm)) hr
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- paper: sec:aux -/
theorem mon_sum_i (D : ℕ) : ∑ m ∈ Mon D, m.1 = L D := by
  have hik := sum_rotate D (fun m => m.1)
  have hkl := sum_rotate D (fun m => m.2.2.1)
  have hs := mon_sum_degree D
  simp only [rotate] at hik hkl
  simp only [totalDegree, sum_add_distrib, mon_sum_j, S_eq] at hs
  omega

/-- paper: sec:aux -/
theorem mon_sum_k (D : ℕ) : ∑ m ∈ Mon D, m.2.2.1 = L D :=
  (sum_rotate D (fun m => m.1)).symm.trans (mon_sum_i D)

/-- paper: sec:aux -/
theorem mon_sum_l (D : ℕ) : ∑ m ∈ Mon D, m.2.2.2 = L D :=
  (sum_rotate D (fun m => m.2.2.1)).symm.trans (mon_sum_k D)

end MmxLean.A
