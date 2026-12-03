import MmxLean.Basic

namespace MmxLean.C

noncomputable section

def b0 (a : ℝ) : ℝ := 2 * a - 3 / 4

def T (a b : ℝ) : ℝ := 2 - 5 * a + 3 * b

def k (a b : ℝ) : ℝ := (2 / 3) * (b - b0 a)

def d (a : ℝ) : ℝ := 1 / 2 - a

def posPart (x : ℝ) : ℝ := max x 0

def Dk (u v κ : ℝ) : ℝ := min (posPart (u - κ) / 4) (posPart (v - κ) / 2)

def δ (v w d : ℝ) : ℝ := posPart (min v d - w)

/-- paper: lem:comparison -/
theorem C1 {a η t1 u v w : ℝ} (ha : 3 / 8 < a) (ha' : a ≤ 2 / 5)
    (hη : b0 a < η) (hη' : η < (25 * a - 9) / 11)
    (_hw : 0 ≤ w) (_hwv : w ≤ v) (_hvu : v ≤ u) (hut : u ≤ t1)
    (hsum : t1 + u + v + w ≤ T a η) :
    min (v + w) (max (T a η / 4) (2 * k a η + Dk u v (k a η))) - δ v w (d a) ≤
        T a η / 4 ∧
    T a η - 10 * k a η = (25 * a - 9 - 11 * η) / 3 ∧
    T a η < 5 * d a := by
  have hid : T a η - 10 * k a η = (25 * a - 9 - 11 * η) / 3 := by
    unfold T k b0
    ring
  have hd : T a η < 5 * d a := by
    unfold T d
    linarith
  refine ⟨?_, hid, hd⟩
  have hk : 0 ≤ k a η := by unfold k; linarith
  have hten : 10 * k a η < T a η := by linarith only [hid, hη']
  let e := δ v w (d a)
  have he : 0 ≤ e := le_max_right _ _
  have hcut : min v (d a) - w ≤ e := le_max_left _ _
  have hfreq : 2 * k a η + Dk u v (k a η) ≤ T a η / 4 + e := by
    by_contra! h
    have hu := min_le_left (posPart (u - k a η) / 4) (posPart (v - k a η) / 2)
    have hv := min_le_right (posPart (u - k a η) / 4) (posPart (v - k a η) / 2)
    change Dk u v (k a η) ≤ _ at hu hv
    have hu' : T a η + 4 * e - 7 * k a η < u := by
      unfold posPart at hu
      rcases le_total (u - k a η) 0 with h₀ | h₀
      · rw [max_eq_right h₀] at hu
        linarith only [hu, h, he, hk, hten]
      · rw [max_eq_left h₀] at hu
        linarith only [hu, h]
    have hv' : T a η / 2 + 2 * e - 3 * k a η < v := by
      unfold posPart at hv
      rcases le_total (v - k a η) 0 with h₀ | h₀
      · rw [max_eq_right h₀] at hv
        linarith only [hv, h, he, hk, hten]
      · rw [max_eq_left h₀] at hv
        linarith only [hv, h]
    rcases le_total v (d a) with hvd | hdv
    · rw [min_eq_left hvd] at hcut
      linarith only [hsum, hut, hu', hv', hcut, he, hten]
    · rw [min_eq_right hdv] at hcut
      linarith only [hsum, hut, hu', hv', hcut, he, hten, hd]
  apply sub_le_iff_le_add.mpr
  exact (min_le_right _ _).trans (max_le (by linarith only [he]) hfreq)

def EH (v w κ : ℝ) : ℝ := min w (2 * κ + posPart (v - κ) / 4)

def EL (u v κ : ℝ) : ℝ := min v (2 * κ + posPart (u - κ) / 4)

def ES (u v w κ : ℝ) : ℝ :=
  min (v + w) (3 * κ / 2 + posPart (u - 3 * κ / 4) / 4)

def M (a b : ℝ) : ℝ :=
  max (max (2 * k a b) (T a b / 16 + 7 * k a b / 4))
    (max (T a b / 10 + 7 * k a b / 5) (T a b / 9 + 7 * k a b / 6))

/-- paper: lem:comparison-typed -/
theorem C2 (a b : ℝ) :
    (∀ {t1 u v w : ℝ}, b0 a ≤ b → 3 * b < a → 0 ≤ w → w ≤ v → v ≤ u → u ≤ t1 →
      t1 + u + v + w ≤ T a b →
      max (max (EH v w (k a b)) (EL u v (k a b))) (ES u v w (k a b)) - δ v w (d a) ≤
        M a b) ∧
    (0 ≤ T a b → (M a b ≤ T a b / 4 ↔ 29 * b ≤ 67 * a - 24)) ∧
    (∀ b' : ℝ, b0 a ≤ b → b ≤ b' → a - b + M a b ≤ a - b' + M a b') := by
  refine ⟨?_, ?_, ?_⟩
  · intro t1 u v w hb hab hw hwv hvu hut hsum
    let t := T a b
    let κ := k a b
    let e := δ v w (d a)
    let m := M a b
    have hm : max (max (2 * κ) (t / 16 + 7 * κ / 4))
        (max (t / 10 + 7 * κ / 5) (t / 9 + 7 * κ / 6)) ≤ m := le_rfl
    rw [max_le_iff, max_le_iff, max_le_iff] at hm
    obtain ⟨⟨hm₀, hm₁⟩, hm₂, hm₃⟩ := hm
    have he : 0 ≤ e := le_max_right _ _
    have hcut : min v (d a) - w ≤ e := le_max_left _ _
    have hk : 0 ≤ κ := by dsimp [κ, k]; linarith only [hb]
    have hd : t ≤ 4 * d a := by dsimp [t, T, d]; linarith only [hab]
    change t1 + u + v + w ≤ t at hsum
    change max (max (EH v w κ) (EL u v κ)) (ES u v w κ) - e ≤ m
    rw [sub_le_iff_le_add, max_le_iff, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply (min_le_right _ _).trans
      dsimp only [posPart]
      rcases le_total (v - κ) 0 with hv | hv
      · rw [max_eq_right hv]
        linarith only [hm₀, he]
      · rw [max_eq_left hv]
        rcases le_total v (d a) with hvd | hdv
        · rw [min_eq_left hvd] at hcut
          linarith only [hm₁, hsum, hut, hvu, hcut, he]
        · rw [min_eq_right hdv] at hcut
          linarith only [hm₁, hsum, hut, hvu, hcut, he, hd]
    · have hlv : EL u v κ ≤ v := min_le_left _ _
      have hlu : EL u v κ ≤ 2 * κ + max (u - κ) 0 / 4 := min_le_right _ _
      rcases le_total (u - κ) 0 with hu | hu
      · rw [max_eq_right hu] at hlu
        linarith only [hm₀, he, hlu]
      · rw [max_eq_left hu] at hlu
        rcases le_total v (d a) with hvd | hdv
        · rw [min_eq_left hvd] at hcut
          linarith only [hm₂, hlv, hlu, hsum, hut, hcut, he]
        · rw [min_eq_right hdv] at hcut
          linarith only [hm₁, hm₂, hlv, hlu, hsum, hut, hcut, hd, he]
    · have hsw : ES u v w κ ≤ v + w := min_le_left _ _
      have hsu : ES u v w κ ≤ 3 * κ / 2 + max (u - 3 * κ / 4) 0 / 4 := min_le_right _ _
      rcases le_total (u - 3 * κ / 4) 0 with hu | hu
      · rw [max_eq_right hu] at hsu
        linarith only [hm₀, he, hsu, hk]
      · rw [max_eq_left hu] at hsu
        linarith only [hm₃, he, hsu, hsw, hsum, hut]
  · intro ht
    simp only [M, T, k, b0, max_le_iff] at *
    constructor
    · rintro ⟨⟨_, h⟩, _⟩
      linarith
    · intro h
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro b' _ hbb
    simp only [M, add_max]
    apply max_le_max <;> apply max_le_max <;> simp only [T, k, b0] <;> linarith

def bs (a : ℝ) : ℝ := (67 * a - 24) / 29

/-- paper: thm:frequency -/
theorem C3 (a c : ℝ) :
    1 / 2 - a / 4 - bs a / 4 = (41 - 48 * a) / 58 ∧
    ((41 - 48 * c) / 58 < c ↔ 41 / 106 < c) ∧
    (41 - 48 * (2 / 5 : ℝ)) / 58 = 109 / 290 ∧
    (109 / 290 : ℝ) = 2 / 5 - 7 / 290 ∧
    bs a - b0 a = (9 / 29) * (a - 1 / 4) ∧
    (bs a < a / 3 ↔ a < 18 / 43) ∧
    (4 * bs a < 6 * a - 2 ↔ a < 19 / 47) ∧
    (3 / 8 < a → a ≤ 2 / 5 →
      b0 a < bs a ∧ bs a < a / 3 ∧ 4 * bs a < 6 * a - 2 ∧ 0 < T a (bs a)) ∧
    (41 - 48 * (3 / 8 : ℝ)) / 58 = 23 / 58 ∧
    (23 / 58 : ℝ) = 3 / 8 + 5 / 232 := by
  unfold bs b0 T
  refine ⟨by ring, ?_, by norm_num, by norm_num, by ring, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro ha ha'
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- paper: prop:frequency-packet -/
theorem C4 (a c : ℝ) :
    1 / 2 - a / 4 - ((25 * a - 9) / 11) / 4 = (31 - 36 * a) / 44 ∧
    (25 * a - 9) / 11 - b0 a = (3 / 11) * (a - 1 / 4) ∧
    (4 * ((25 * a - 9) / 11) < 6 * a - 2 ↔ a < 7 / 17) ∧
    ((31 - 36 * c) / 44 < c ↔ 31 / 80 < c) := by
  unfold b0
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- paper: thm:rate10641 -/
theorem C5_cutoff {c₀ c L K : ℝ} (τ : ℕ) (hL : c₀ * τ ≤ L + K) (_hc : c < c₀)
    (hK : K ≤ (c₀ - c) * τ) : c * τ ≤ L := by
  linarith only [hL, hK]

/-- paper: thm:rate10641 -/
theorem C5 {α : ℝ} (hα : 0 < α) (hα' : α < 106 / 41) :
    let lam := 1 / α
    let c₀ := min lam (2 / 5)
    41 / 106 < c₀ ∧ c₀ ≤ 2 / 5 ∧ 0 < lam - (41 - 48 * c₀) / 58 ∧
    ∃ c : ℝ, 3 / 8 < c ∧ c < c₀ ∧
      (lam - (41 - 48 * c₀) / 58) / 2 ≤ lam - (41 - 48 * c) / 58 := by
  intro lam c₀
  have hlam : 41 / 106 < lam := (lt_div_iff₀ hα).mpr (by linarith only [hα'])
  have hc₀ : 41 / 106 < c₀ := lt_min hlam (by norm_num)
  have hle : c₀ ≤ lam := min_le_left _ _
  let gap := lam - (41 - 48 * c₀) / 58
  have hgap : 0 < gap := by dsimp [gap]; linarith only [hc₀, hle]
  let ε := min ((c₀ - 3 / 8) / 2) (gap / 2)
  have hε : 0 < ε := lt_min (by linarith only [hc₀]) (by linarith only [hgap])
  have hleft : ε ≤ (c₀ - 3 / 8) / 2 := min_le_left _ _
  have hright : ε ≤ gap / 2 := min_le_right _ _
  refine ⟨hc₀, min_le_right _ _, hgap, c₀ - ε, ?_, by linarith only [hε], ?_⟩
  · linarith only [hc₀, hleft]
  · dsimp only [gap] at hright
    linarith only [hright, hε]

end

end MmxLean.C
