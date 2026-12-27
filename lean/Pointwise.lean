import Mathlib

/-!
# Random intervals and a lower bound at all centers

The short branch uses a uniform seed in the open unit interval. Its two
one-sided miss probabilities are computed using Lebesgue measure, including
the cases where the affine threshold is outside the unit interval.

For the converse, a rule may output an arbitrary set depending on a center
and a random seed. The input at center z is the constant sample z^n. The
probability space describes the seed only. The statistical model supplies
the probabilities D and B of two disjoint constant samples under each
two-point experiment. The last theorem takes the corresponding error
budgets as hypotheses and does not require a maximizing center.
-/

namespace Pointwise

open Set MeasureTheory

section ShortBranch

/-- An affine threshold clipped to the unit interval. -/
noncomputable def clip (a : ℝ) : ℝ := max (min 1 a) 0

noncomputable def tangent (L t r : ℝ) : ℝ := 1 / 2 + L * (r - t)

/-- Right endpoint relative to the center. -/
noncomputable def shift (L t u : ℝ) : ℝ := t + (u - 1 / 2) / L

noncomputable def interval (L t z u : ℝ) : Set ℝ :=
  Icc (z + shift L t u - 2 * t) (z + shift L t u)

/-- Lebesgue probability over the open unit interval. -/
noncomputable def missRate (L t z y : ℝ) : ℝ :=
  (volume {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ y ∉ interval L t z u}).toReal

theorem clip_bounds (a : ℝ) : 0 ≤ clip a ∧ clip a ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_left _ _) zero_le_one⟩

theorem clip_mono : Monotone clip := by
  intro a b h
  exact max_le_max (min_le_min le_rfl h) le_rfl

theorem clip_at_center (L t : ℝ) : clip (tangent L t t) = 1 / 2 := by
  norm_num [clip, tangent]

theorem shift_range {L t u : ℝ} (hL : 0 < L) (hLt : 1 ≤ 2 * L * t)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ shift L t u ∧ shift L t u ≤ 2 * t := by
  have hlo : -t ≤ (u - 1 / 2) / L :=
    (le_div_iff₀ hL).mpr (by linarith [hu.1])
  have hhi : (u - 1 / 2) / L ≤ t :=
    (div_le_iff₀ hL).mpr (by linarith [hu.2])
  unfold shift
  constructor <;> linarith

theorem interval_geometry {L t z u : ℝ} (hL : 0 < L) (hLt : 1 ≤ 2 * L * t)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    z ∈ interval L t z u ∧
    ∀ a ∈ interval L t z u, ∀ b ∈ interval L t z u, |a - b| ≤ 2 * t := by
  obtain ⟨h₁, h₂⟩ := shift_range hL hLt hu
  constructor
  · exact ⟨by linarith, by linarith⟩
  · intro a ha b hb
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

theorem right_miss {L t r : ℝ} (z : ℝ) (hL : 0 < L) (hLt : 1 ≤ 2 * L * t)
    (hr : 0 ≤ r) : missRate L t z (z + r) = clip (tangent L t r) := by
  have he : {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ z + r ∉ interval L t z u} =
      Ioo (0 : ℝ) (min 1 (tangent L t r)) := by
    ext u
    change (u ∈ Ioo (0 : ℝ) 1 ∧ z + r ∉ interval L t z u) ↔
      0 < u ∧ u < min 1 (tangent L t r)
    constructor
    · rintro ⟨hu, hm⟩
      have hs := (shift_range hL hLt hu).2
      have ht : shift L t u < r := by
        by_contra! hn
        exact hm ⟨by linarith, by linarith⟩
      have hd := (div_lt_iff hL).mp (show (u - 1 / 2) / L < r - t by
        unfold shift at ht
        linarith)
      exact ⟨hu.1, lt_min hu.2 (by unfold tangent; linarith)⟩
    · rintro ⟨hu, hv⟩
      obtain ⟨hu1, hb⟩ := lt_min_iff.mp hv
      have hd : (u - 1 / 2) / L < r - t := (div_lt_iff hL).mpr (by
        unfold tangent at hb
        linarith)
      refine ⟨⟨hu, hu1⟩, ?_⟩
      intro h
      have hh := h.2
      unfold shift at hh
      linarith
  unfold missRate
  rw [he, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal']
  rfl

theorem left_miss {L t r : ℝ} (z : ℝ) (hL : 0 < L) (hLt : 1 ≤ 2 * L * t)
    (hr : 0 ≤ r) : missRate L t z (z - r) = clip (tangent L t r) := by
  have he : {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ z - r ∉ interval L t z u} =
      Ioo (max 0 (1 - tangent L t r)) 1 := by
    ext u
    change (u ∈ Ioo (0 : ℝ) 1 ∧ z - r ∉ interval L t z u) ↔
      max 0 (1 - tangent L t r) < u ∧ u < 1
    constructor
    · rintro ⟨hu, hm⟩
      have hs := (shift_range hL hLt hu).1
      have ht : 2 * t - r < shift L t u := by
        by_contra! hn
        exact hm ⟨by linarith, by linarith⟩
      have hd := (lt_div_iff hL).mp (show t - r < (u - 1 / 2) / L by
        unfold shift at ht
        linarith)
      exact ⟨max_lt hu.1 (by unfold tangent; linarith), hu.2⟩
    · rintro ⟨hv, hu⟩
      obtain ⟨hu0, hb⟩ := max_lt_iff.mp hv
      have hd : t - r < (u - 1 / 2) / L := (lt_div_iff hL).mpr (by
        unfold tangent at hb
        linarith)
      refine ⟨⟨hu0, hu⟩, ?_⟩
      intro h
      have hh := h.1
      unfold shift at hh
      linarith
  unfold missRate
  rw [he, Real.volume_Ioo, ENNReal.toReal_ofReal']
  have ha : 1 - max 0 (1 - tangent L t r) = min 1 (tangent L t r) := by
    rcases le_total (tangent L t r) 1 with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  rw [ha]
  rfl

end ShortBranch

section Seeds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The seed probability of an event. -/
noncomputable def prob (μ : Measure Ω) (A : Set Ω) : ℝ := (μ A).toReal

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem prob_le (A : Set Ω) : prob μ A ≤ 1 := by
  have h := ENNReal.toReal_mono (measure_ne_top μ univ)
    (measure_mono (μ := μ) (subset_univ A))
  simpa [prob] using h

private theorem prob_subset {A B : Set Ω} (h : A ⊆ B) : prob μ A ≤ prob μ B :=
  ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono h)

private theorem prob_union (A B : Set Ω) : prob μ (A ∪ B) ≤ prob μ A + prob μ B := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top μ A, measure_ne_top μ B⟩) (measure_union_le (μ := μ) A B)
  rwa [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)] at h

private theorem prob_add (A B : Set Ω) (hB : MeasurableSet B) :
    prob μ (A ∪ B) + prob μ (A ∩ B) = prob μ A + prob μ B := by
  have h := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ) A hB)
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h
  exact h

/-- The output at a constant sample z, depending on the independent seed. -/
noncomputable def miss (C : ℝ → Ω → Set ℝ) (z y : ℝ) : Set Ω := {u | y ∉ C z u}

/-- This pairwise definition permits unbounded sets on the other branch. -/
noncomputable def short (C : ℝ → Ω → Set ℝ) (w z : ℝ) : Set Ω :=
  {u | ∀ a ∈ C z u, ∀ b ∈ C z u, |a - b| ≤ w}

/-- Short outputs that miss both nearby alternatives. -/
noncomputable def both (C : ℝ → Ω → Set ℝ) (t w z : ℝ) : Set Ω :=
  short C w z ∩ (miss C z (z + t) ∩ miss C z (z - t))

omit [MeasurableSpace Ω] in
theorem near_union {C : ℝ → Ω → Set ℝ} {t w : ℝ} (z : ℝ) (hw : w < 2 * t) :
    short C w z ⊆ miss C z (z + t) ∪ miss C z (z - t) := by
  intro u hu
  change z + t ∉ C z u ∨ z - t ∉ C z u
  by_cases h : z + t ∈ C z u
  · right
    intro h'
    have hdist := hu _ h _ h'
    linarith [(abs_le.mp hdist).2]
  · exact Or.inl h

theorem near_sum {C : ℝ → Ω → Set ℝ} {t w δ : ℝ} (z : ℝ) (hw : w < 2 * t)
    (hm : MeasurableSet (miss C z (z - t)))
    (hs : 1 - δ ≤ prob μ (short C w z)) :
    1 - δ + prob μ (both C t w z) ≤
      prob μ (miss C z (z + t)) + prob μ (miss C z (z - t)) := by
  rw [← prob_add μ _ _ hm]
  exact add_le_add (hs.trans (prob_subset μ (near_union z hw)))
    (prob_subset μ (inter_subset_right))

omit [MeasurableSpace Ω] in
theorem far_union {C : ℝ → Ω → Set ℝ} {t w y a : ℝ} (ht : 0 ≤ t)
    (hfar : w + t < |a - y|) :
    short C w y ⊆ miss C y a ∪ both C t w y := by
  intro u hu
  by_cases ha : a ∈ C y u
  · right
    refine ⟨hu, ?_, ?_⟩
    · intro h
      have hdist := abs_le.mp (hu _ ha _ h)
      exact (not_le.mpr hfar) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · intro h
      have hdist := abs_le.mp (hu _ ha _ h)
      exact (not_le.mpr hfar) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact Or.inl ha

theorem far_miss {C : ℝ → Ω → Set ℝ} {t w δ y a : ℝ} (ht : 0 ≤ t)
    (hfar : w + t < |a - y|) (hs : 1 - δ ≤ prob μ (short C w y)) :
    1 - δ - prob μ (both C t w y) ≤ prob μ (miss C y a) :=
  sub_le_iff_le_add.mpr
    ((hs.trans (prob_subset μ (far_union ht hfar))).trans (prob_union μ _ _))

end Seeds

/-! ## Transfer of the supporting line and control of the short branch

The derivative estimates leading to the supporting line are analytic
inputs. The lemmas below give its change of coordinates, the resulting
miss bound and the correction at the other endpoint of a mixture.
-/

/-- Transfer a lower supporting line for G through an increasing concave
change of coordinates. Here g and v are the two slopes at y₀. -/
theorem support_transfer {y y₀ g v t τ G : ℝ} (hg : 0 < g) (hv : 0 < v)
    (hy : 1 / 2 < y₀ * g) (hc : y₀ * v ≤ t)
    (hτ : τ ≤ t + v * (y - y₀)) (hG : 1 / 2 + g * (y - y₀) ≤ G) :
    0 < g / v ∧ 1 ≤ 2 * (g / v) * t ∧ tangent (g / v) t τ ≤ G := by
  have hp : 0 < g / v := div_pos hg hv
  refine ⟨hp, ?_, ?_⟩
  · have he : (g / v) * (y₀ * v) = y₀ * g := by
      rw [mul_comm y₀ v, ← mul_assoc, div_mul_cancel₀ g hv.ne', mul_comm]
    linarith only [hy, he, mul_le_mul_of_nonneg_left hc hp.le]
  · have he : (g / v) * (v * (y - y₀)) = g * (y - y₀) := by
      rw [← mul_assoc, div_mul_cancel₀ g hv.ne']
    unfold tangent
    linarith only [he, hG, mul_le_mul_of_nonneg_left hτ hp.le]

theorem miss_distance {L t : ℝ} (z a : ℝ) (hL : 0 < L) (hLt : 1 ≤ 2 * L * t) :
    missRate L t z a = clip (tangent L t |a - z|) := by
  rcases le_total z a with h | h
  · have ha := right_miss z hL hLt (sub_nonneg.mpr h)
    rw [show z + (a - z) = a by ring] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ha
  · have ha := left_miss z hL hLt (sub_nonneg.mpr h)
    rw [show z - (z - a) = a by ring] at ha
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ha

/-- The tangent bound at the largest permitted distance is enough to
control the probability of missing an arbitrary admissible mean. -/
theorem short_budget {L t z a τ D B β : ℝ} (hL : 0 < L) (hLt : 1 ≤ 2 * L * t)
    (ha : |a - z| ≤ τ) (hD : 0 < D) (hB : B ≤ β)
    (hs : tangent L t τ ≤ (β - B) / D) :
    missRate L t z a * D + B ≤ β := by
  rw [miss_distance z a hL hLt]
  have h : tangent L t |a - z| ≤ tangent L t τ := by
    unfold tangent
    linarith only [mul_le_mul_of_nonneg_left ha hL.le]
  have hc : clip (tangent L t |a - z|) ≤ (β - B) / D :=
    max_le ((min_le_right _ _).trans (h.trans hs))
      (div_nonneg (sub_nonneg.mpr hB) hD.le)
  linarith only [(le_div_iff₀ hD).mp hc]

/-- A power difference estimate on the positive part of a bounded interval. -/
theorem pow_difference {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) (n : ℕ) :
    b ^ (n + 1) - a ^ (n + 1) ≤ ((n : ℝ) + 1) * M ^ n * (b - a) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hm : 0 ≤ M := hb0.trans hb
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := mul_le_mul_of_nonneg_right ih hb0
    have hc := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ ((n : ℝ) + 1) * M ^ n * (b - a) from
        mul_nonneg (by positivity) (sub_nonneg.mpr hab))
    have hz := mul_le_mul_of_nonneg_right
      (pow_le_pow_left ha (hab.trans hb) (n + 1)) (sub_nonneg.mpr hab)
    rw [Nat.cast_succ]
    rw [pow_succ b (n+1), pow_succ a (n+1)]
    rw [pow_succ M n] at hz ⊢
    linarith only [hi, hc, hz]

/-- In the independent mixture model the adversary can also put its
entire contamination at the remote point. An elementary tail estimate
reduces the second endpoint to the first one. -/
theorem mixture_endpoint {e x u β : ℝ} (n : ℕ)
    (he : 0 ≤ e) (he' : e ≤ 1 / 64) (hx : 0 ≤ x) (hx' : x ≤ 1 / 4)
    (hu : 0 ≤ u)
    (htail : ((n : ℝ) + 1) * (27 / 100 : ℝ) ^ n ≤ β - ((1-e)*x)^(n+1))
    (hmain : u * (1 - (1-e)*x)^(n+1) + ((1-e)*x)^(n+1) ≤ β) :
    u * ((1-e)*(1-x))^(n+1) + (e + (1-e)*x)^(n+1) ≤ β := by
  have h0 : 0 ≤ 1 - e := by linarith
  have h1 : 1 - e ≤ 1 := by linarith
  have h2 : 0 ≤ (1-e)*x := mul_nonneg h0 hx
  have h3 : (1-e)*x ≤ x := by linarith [mul_nonneg he hx]
  have h4 : e + (1-e)*x ≤ 27/100 := by linarith
  have hd := pow_difference h2 (show (1-e)*x ≤ e + (1-e)*x by linarith) h4 n
  rw [add_sub_cancel_right] at hd
  have hf : (e + (1-e)*x)^(n+1) - ((1-e)*x)^(n+1) ≤ (β - ((1-e)*x)^(n+1)) * e :=
    hd.trans (mul_le_mul_of_nonneg_right htail he)
  have h5 := pow_le_pow_left (show 0 ≤ (1-e)*(1-x) from mul_nonneg h0 (by linarith))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h3 1) h0) (n+1)
  rw [mul_pow (1-e) (1-(1-e)*x)] at h5
  have h6 : (1-e)^(n+1) ≤ 1-e := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left h0 h1 n) h0
  have h7 := h5.trans (mul_le_mul_of_nonneg_right h6
    (pow_nonneg (show 0 ≤ 1 - (1-e)*x by linarith) _))
  linarith only [hf, mul_le_mul_of_nonneg_left h7 hu,
    mul_le_mul_of_nonneg_left hmain h0]

/-- Restoring the full-line branch with probability δ. -/
theorem full_budget {u p q β δ : ℝ} (hδ : δ < 1) (hβ : β = δ / (1 - δ))
    (hrisk : u * p + q ≤ β) :
    (1 - δ) * (u * p + q) ≤ δ := by
  have hp : 0 < 1 - δ := by linarith
  rw [hβ] at hrisk
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp hrisk

/-- With x less than 1/4, the other support points in the two experiments
are farther than w+t from their respective clean means. -/
theorem centers_far (z : ℝ) {t w x : ℝ} (ht : 0 < t) (hw : w < 2 * t)
    (hx : 0 < x) (hx4 : x < 1 / 4) :
    w + t < |z + t - (z + t / x)| ∧ w + t < |z - t - (z - t / x)| := by
  have h4 : 4 * t < t / x := (lt_div_iff hx).mpr (by
    nlinarith [mul_lt_mul_of_pos_left hx4 ht])
  constructor
  · linarith [neg_le_abs (z + t - (z + t / x))]
  · linarith [le_abs_self (z - t - (z - t / x))]

/-- D multiplies the miss probability at the near input.
B multiplies the miss probability at the far input. -/
theorem two_signs {δ D B a b c d m M : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hnear : 1 - δ + m ≤ a + b) (hp : 1 - δ - M ≤ c) (hn : 1 - δ - M ≤ d)
    (herrp : D * a + B * c ≤ δ) (herrn : D * b + B * d ≤ δ) :
    (1 - δ) * (D + 2 * B) + D * m ≤ 2 * δ + 2 * B * M := by
  linarith only [mul_le_mul_of_nonneg_left hnear hD, mul_le_mul_of_nonneg_left hp hB,
    mul_le_mul_of_nonneg_left hn hB, herrp, herrn]

/-- The near and far terms involve the same function of the center.
An upper bound valid at every center therefore holds at its supremum. -/
theorem sup_step {δ D B : ℝ} (m : ℝ → ℝ) (hB : 0 ≤ B) (hDB : 2 * B ≤ D)
    (hm : 0 ≤ m 0) (hb : BddAbove (range m))
    (h : ∀ z, (1 - δ) * (D + 2 * B) + D * m z ≤
      2 * δ + 2 * B * sSup (range m)) :
    (1 - δ) * (D / 2 + B) ≤ δ := by
  have hz : 0 ≤ sSup (range m) := hm.trans (le_csSup hb (mem_range_self (0 : ℝ)))
  rcases lt_or_eq_of_le (show 0 ≤ D by linarith) with hD | hD
  · have hu : sSup (range m) ≤
        (2 * δ + 2 * B * sSup (range m) - (1 - δ) * (D + 2 * B)) / D := by
      apply csSup_le (range_nonempty m)
      rintro _ ⟨z, rfl⟩
      apply (le_div_iff₀ hD).mpr
      linarith only [h z]
    have hbound := (le_div_iff₀ hD).mp hu
    linarith only [hbound, mul_le_mul_of_nonneg_right hDB hz]
  · have hzero : B = 0 := by linarith
    have h0 := h 0
    rw [← hD, hzero] at h0 ⊢
    linarith

/-- The risk constraints use the two disjoint inputs from each sign of
the two-point construction. No symmetry or translation invariance of the
output map is imposed. All probabilities here are over the seed. -/
theorem all_centers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : ℝ → Ω → Set ℝ) {t w x δ D B : ℝ}
    (ht : 0 < t) (hw : w < 2 * t) (hx : 0 < x) (hx4 : x < 1 / 4)
    (hB : 0 ≤ B) (hDB : 2 * B ≤ D)
    (hmeas : ∀ z a, MeasurableSet (miss C z a))
    (hwidth : ∀ z, 1 - δ ≤ prob μ (short C w z))
    (hplus : ∀ z, D * prob μ (miss C z (z + t)) +
        B * prob μ (miss C (z + t / x) (z + t)) ≤ δ)
    (hminus : ∀ z, D * prob μ (miss C z (z - t)) +
        B * prob μ (miss C (z - t / x) (z - t)) ≤ δ) :
    (1 - δ) * (D / 2 + B) ≤ δ := by
  let m : ℝ → ℝ := fun z => prob μ (both C t w z)
  have hb : BddAbove (range m) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact prob_le μ _
  have hb' (z : ℝ) : m z ≤ sSup (range m) := le_csSup hb (mem_range_self z)
  refine sup_step m hB hDB ENNReal.toReal_nonneg hb ?_
  intro z
  obtain ⟨hp, hn⟩ := centers_far z ht hw hx hx4
  have hnear := near_sum μ z hw (hmeas z (z - t)) (hwidth z)
  have hr := far_miss μ ht.le hp (hwidth (z + t / x))
  have hl := far_miss μ ht.le hn (hwidth (z - t / x))
  exact two_signs (by linarith : 0 ≤ D) hB hnear
    ((sub_le_sub_left (hb' (z + t / x)) (1 - δ)).trans hr)
    ((sub_le_sub_left (hb' (z - t / x)) (1 - δ)).trans hl)
    (hplus z) (hminus z)

end Pointwise

#print axioms Pointwise.clip_bounds
#print axioms Pointwise.clip_mono
#print axioms Pointwise.clip_at_center
#print axioms Pointwise.shift_range
#print axioms Pointwise.interval_geometry
#print axioms Pointwise.right_miss
#print axioms Pointwise.left_miss
#print axioms Pointwise.near_union
#print axioms Pointwise.near_sum
#print axioms Pointwise.far_union
#print axioms Pointwise.far_miss
#print axioms Pointwise.support_transfer
#print axioms Pointwise.miss_distance
#print axioms Pointwise.short_budget
#print axioms Pointwise.pow_difference
#print axioms Pointwise.mixture_endpoint
#print axioms Pointwise.full_budget
#print axioms Pointwise.centers_far
#print axioms Pointwise.two_signs
#print axioms Pointwise.sup_step
#print axioms Pointwise.all_centers
