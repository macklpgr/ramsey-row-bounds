/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushPerturb

/-!
# Optimizing the density thresholds

Maximize the score times a power of the threshold increments, over both
thresholds and both probability simplices. An increase or a decrease
in either increment then gives a test for the row factors.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {h h' D δ γ : ℝ} {H : ℕ} {X : Finset ι}
    {A : Layer ι h} {B : Layer ι h'}

/-- Raise the threshold without changing the column weights. -/
def Layer.shift (A : Layer ι h) (δ : ℝ) : Layer ι h := {A with d := A.d + δ}

/-- A uniform bound on the joint score, penalized by both threshold increments. -/
def Sweep (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (D : ℝ) : Prop :=
  ∀ δ γ : ℝ, 0 < δ → 0 < γ → δ ≤ 1 → γ ≤ 1 →
    Joint H X (A.shift δ) (B.shift γ) (D / (δ * γ) ^ H)

/-- Moving just one threshold, keeping its column weights fixed. -/
def Locked (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (δ : ℝ) : Prop :=
  ∀ t : ℝ, -0.125 ≤ t → t ≤ 0.125 →
    (1 + t) ^ H * value H X (A.shift (t * δ)) B ≤ value H X A B

theorem Winner.below (o : Winner H X A B) : A.d < 1 := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ X, rows H X A B i) ≠ 0 by
    rw [o.row_unit]; norm_num)
  have he := o.active ((o.row_nn i).lt_of_ne (Ne.symm hi))
  exact (A.mass_gt o.maximal.total he).trans_le (A.mass_le o.nn o.maximal.total i)

/-- The interval of permitted changes is uniform since every threshold
starts at or above 0.16. -/
private theorem locked_of_max (hd : 0.16 ≤ A.d) (hδ : 0 < δ) (hγ : 0 < γ)
    (o : Winner H X (A.shift δ) B)
    (hm : ∀ a ∈ Set.Icc (0 : ℝ) 1, (a * γ) ^ H * value H X (A.shift a) B ≤
      (δ * γ) ^ H * value H X (A.shift δ) B) :
    Locked H X (A.shift δ) B δ := by
  intro t ht ht'
  have hu : A.d + δ < 1 := o.below
  have ha : (1 + t) * δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) hδ.le, by nlinarith⟩
  have he : (A.shift δ).shift (t * δ) = A.shift ((1 + t) * δ) := by
    simp only [Layer.shift, add_mul, one_mul, add_assoc]
  have hc := hm _ ha
  rw [mul_assoc, mul_pow, mul_comm ((1 + t) ^ H), mul_assoc] at hc
  rw [he]
  exact le_of_mul_le_mul_left hc (by positivity)

theorem failed_sweep [Fintype ι] (hH : 0 < H) (ha : 0 < h) (hb : 0 < h')
    (hd : 0 ≤ D) (hp : 0.16 ≤ A.d) (hq : 0.16 ≤ B.d)
    (hf : ¬ Sweep H X A B D) :
    A.Y.Nonempty ∧ B.Y.Nonempty ∧ ∃ (δ γ : ℝ) (α β : ι → ℝ),
      0 < δ ∧ 0 < γ ∧ δ ≤ 1 ∧ γ ≤ 1 ∧
      Winner H X ((A.shift δ).weight α) ((B.shift γ).weight β) ∧
      Locked H X ((A.shift δ).weight α) ((B.shift γ).weight β) δ ∧
      Locked H X ((B.shift γ).weight β) ((A.shift δ).weight α) γ ∧
      D / (δ * γ) ^ H < value H X ((A.shift δ).weight α) ((B.shift γ).weight β) := by
  unfold Sweep at hf
  push Not at hf
  obtain ⟨e, f, he, hf, he', hf', hbad⟩ := hf
  obtain ⟨hy, hz, u, v, w, h₀⟩ := failed_joint hH ha hb (div_nonneg hd (by positivity)) hbad
  let F (t : (ℝ × ℝ) × (ι → ℝ) × (ι → ℝ)) :=
    (t.1.1 * t.1.2) ^ H * value H X ((A.shift t.1.1).weight t.2.1) ((B.shift t.1.2).weight t.2.2)
  have hc : Continuous F := by
    simp only [F, value, Layer.part, Layer.base, Layer.raw, Layer.weight, Layer.shift,
      Pi.one_apply, mul_one]
    fun_prop (disch := first | exact Or.inr ha.le | exact Or.inr hb.le)
  have ht := (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hs := (ht.prod ht).prod ((simplex_compact A.Y).prod (simplex_compact B.Y))
  obtain ⟨⟨⟨δ, γ⟩, α, β⟩, ⟨⟨⟨hδ, hδ'⟩, hγ, hγ'⟩, hα, hβ⟩, hm⟩ :=
    hs.exists_isMaxOn ⟨((e, f), u, v), ⟨⟨he.le, he'⟩, hf.le, hf'⟩, w.unitA, w.unitB⟩ hc.continuousOn
  have h₁ : D < F ((e, f), u, v) := by
    unfold F
    dsimp
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp h₀
  let U := (A.shift δ).weight α
  let V := (B.shift γ).weight β
  have h₂ : D < (δ * γ) ^ H * value H X U V :=
    h₁.trans_le (hm (a := ((e, f), u, v)) ⟨⟨⟨he.le, he'⟩, hf.le, hf'⟩, w.unitA, w.unitB⟩)
  have hδ₀ : 0 < δ := hδ.lt_of_ne (by
    rintro rfl
    simp [zero_pow hH.ne'] at h₂
    exact hd.not_gt h₂)
  have hγ₀ : 0 < γ := hγ.lt_of_ne (by
    rintro rfl
    simp [zero_pow hH.ne'] at h₂
    exact hd.not_gt h₂)
  have hv : 0 < value H X U V := pos_of_mul_pos_right (hd.trans_lt h₂) (by positivity)
  have o : Winner H X U V := by
    refine ⟨hH, ha, hb, hα, hβ, hv, ?_⟩
    by_contra hb'
    obtain ⟨_, _, u', v', o', hx⟩ := failed_joint hH ha hb hv.le hb'
    apply hx.not_ge
    apply le_of_mul_le_mul_left _ (show 0 < (δ * γ) ^ H by positivity)
    exact hm (a := ((δ, γ), u', v')) ⟨⟨⟨hδ, hδ'⟩, hγ, hγ'⟩, o'.unitA, o'.unitB⟩
  refine ⟨hy, hz, δ, γ, α, β, hδ₀, hγ₀, hδ', hγ', o, ?_, ?_, ?_⟩
  · apply locked_of_max (A := A.weight α) hp hδ₀ hγ₀ o
    intro a ha'
    exact hm (a := ((a, γ), α, β)) ⟨⟨ha', hγ, hγ'⟩, hα, hβ⟩
  · apply locked_of_max (A := B.weight β) hq hγ₀ hδ₀ o.swap
    intro b hb'
    rw [value_swap, value_swap H X ((B.weight β).shift γ) U, mul_comm b δ, mul_comm γ δ]
    exact hm (a := ((δ, b), α, β)) ⟨⟨⟨hδ, hδ'⟩, hb'⟩, hα, hβ⟩
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact h₂


/-- Relative loss of the positive part when the increment is increased
by a unit fraction of its present value. -/
def Layer.sensitivity (A : Layer ι h) (δ : ℝ) (i : ι) := δ * A.total / A.base i

def change (H : ℕ) (t y : ℝ) := max ((1 + t) * (1 - t * y)) 0 ^ H

private lemma change_nn (H : ℕ) (t y : ℝ) : 0 ≤ change H t y :=
  pow_nonneg (le_max_right ..) _

private lemma Layer.change_id (A : Layer ι h) {t : ℝ} (ht : -0.125 ≤ t)
    {i : ι} (hi : 0 < A.base i) :
    A.part H i * change H t (A.sensitivity δ i) =
      (1 + t) ^ H * (A.shift (t * δ)).part H i := by
  have he : (A.shift (t * δ)).base i = A.base i - t * δ * A.total := by
    simp only [base, raw, shift, total, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by simp only [Pi.one_apply]; ring
  have h : 0 ≤ 1 + t := by linarith
  rw [part, part, change, sensitivity, he, max_eq_left hi.le, ← mul_pow, ← mul_pow,
    mul_max_of_nonneg _ _ hi.le, mul_max_of_nonneg _ _ h, mul_zero, mul_zero]
  congr 2
  field_simp

theorem Locked.test (o : Winner H X A B) (hl : Locked H X A B δ)
    {t : ℝ} (ht : -0.125 ≤ t) (ht' : t ≤ 0.125) :
    ∑ i ∈ X, rows H X A B i * change H t (A.sensitivity δ i) ≤ 1 := by
  apply le_of_mul_le_mul_left _ o.pos
  rw [mul_one]
  refine le_trans ?_ (hl t ht ht')
  rw [mul_sum]
  conv_rhs => rw [value, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with he | hi
  · rw [← he, zero_mul, mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..))
  rw [← mul_assoc, rows, mul_div_cancel₀ _ o.pos.ne', mul_right_comm,
    A.change_id ht (o.active hi), mul_assoc]


private theorem change_large {t y : ℝ} (h : 1e36 ≤ (H : ℝ))
    (ht : 1 + 1e-20 ≤ (1 + t) * (1 - t * y)) :
    1e16 ≤ change H t y := by
  calc
    _ ≤ 1 + (H : ℝ) * 1e-20 := by linarith
    _ ≤ (1 + 1e-20) ^ (H : ℝ) :=
      one_add_mul_self_le_rpow_one_add (by norm_num) (by linarith)
    _ ≤ _ := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) (ht.trans (le_max_left ..)) _

/-- A single error controls both the change of column measure and the
relative loss under a threshold shift. -/
def Layer.error (A : Layer ι h) (H : ℕ) (δ : ℝ) (i : ι) :=
  |A.diff H i| + 1e-19 * (change H 1e-10 (A.sensitivity δ i) +
    change H (-1e-10) (A.sensitivity δ i))

theorem Layer.error_nn (A : Layer ι h) (H : ℕ) (δ : ℝ) (i : ι) : 0 ≤ A.error H δ i :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (change_nn ..) (change_nn ..)))

theorem Locked.small (o : Winner H X A B) (hl : Locked H X A B δ)
    (hc : ∑ i ∈ X, rows H X A B i * |A.diff H i| ≤ 4e-18) :
    ∑ i ∈ X, rows H X A B i * |A.error H δ i| ≤ 5e-18 := by
  have hp := hl.test o (t := 1e-10) (by norm_num) (by norm_num)
  have hn := hl.test o (t := -1e-10) (by norm_num) (by norm_num)
  simp only [abs_of_nonneg (A.error_nn H δ _)]
  simp only [Layer.error, mul_add,
    mul_left_comm (rows H X A B _) (1e-19 : ℝ), sum_add_distrib, ← mul_sum]
  linarith only [hc, hp, hn]

/-- Row factor at unit sensitivity. -/
def Layer.reference (A : Layer ι h) (δ : ℝ) := 1 + A.d / δ

theorem Layer.reference_pos (hd : 0 ≤ A.d) (hδ : 0 < δ) : 0 < A.reference δ := by
  unfold reference
  positivity

theorem Layer.regular (A : Layer ι h) (h : 1e36 ≤ (H : ℝ))
    (ht : 0 < A.total) (hd : 0 ≤ A.d) (hδ : 0 < δ) {i : ι}
    (hi : 0 < A.base i) (he : |A.error H δ i| ≤ 0.000001) :
    |A.diff H i| ≤ 0.000001 ∧ |A.factor i - A.reference δ| ≤ 1e-9 * A.reference δ := by
  let y := A.sensitivity δ i
  have hp := change_nn H 1e-10 y
  have hn := change_nn H (-1e-10) y
  have hz : |A.diff H i| + 1e-19 * (change H 1e-10 y + change H (-1e-10) y) ≤ 0.000001 :=
    (le_abs_self _).trans he
  refine ⟨by linarith only [hz, hp, hn], ?_⟩
  have hc : |y - 1| ≤ 1e-9 := by
    rw [abs_le]
    constructor
    · by_contra! h'
      have hl := change_large (y := y) (t := 1e-10) h (by linarith)
      linarith only [hl, hn, hz, abs_nonneg (A.diff H i)]
    by_contra! h'
    have hl := change_large (y := y) (t := -1e-10) h (by linarith)
    linarith only [hl, hp, hz, abs_nonneg (A.diff H i)]
  have heq : A.factor i - A.reference δ = (y - 1) * (A.d / δ) := by
    unfold factor reference y sensitivity
    field_simp
    linarith only [congrArg (fun z ↦ z * δ) (A.base_eq ht i)]
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hd hδ.le)]
  exact mul_le_mul hc (le_add_of_nonneg_left zero_le_one) (by positivity) (by norm_num)


end DiagonalRamseyImpl.Push
