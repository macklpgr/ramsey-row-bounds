/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushMoments

/-!
# One set of columns at a two-colour optimum

Tilt the powered column weights by any nonnegative function. A power mean
inequality and the first variation at one give an exact marginal identity.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology

variable {ι : Type} {h : ℝ} {μ : ι → ℝ} {X : Finset ι} {H : ℕ}

open scoped Classical

/-- A graph, threshold, column set and weights. The power is a parameter. -/
structure Layer (ι : Type) (h : ℝ) where
  G : SimpleGraph ι
  d : ℝ
  Y : Finset ι
  ν : ι → ℝ

namespace Layer

variable (A : Layer ι h)

def raw (i : ι) (f : ι → ℝ) :=
  ∑ j ∈ A.Y, A.ν j ^ h * (link A.G i j - A.d) * f j

def base (i : ι) := A.raw i 1

def part (H : ℕ) (i : ι) := max (A.base i) 0 ^ H

def ratio (i : ι) (f : ι → ℝ) := A.raw i f / A.base i

def gain (H : ℕ) (i : ι) (f : ι → ℝ) := max (A.ratio i f) 0 ^ H

def cost (f : ι → ℝ) := (∑ j ∈ A.Y, A.ν j * (f j) ^ h⁻¹) ^ h

theorem part_nn (H : ℕ) (i : ι) : 0 ≤ A.part H i := pow_nonneg (le_max_right ..) _

theorem cost_nn (hn : ∀ i, 0 ≤ A.ν i) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ A.cost f :=
  Real.rpow_nonneg (sum_nonneg fun j _ ↦ mul_nonneg (hn j) (Real.rpow_nonneg (hf j) _)) _

theorem cost_one (hw : ∑ j ∈ A.Y, A.ν j = 1) : A.cost 1 = 1 := by simp [cost, hw]

theorem ratio_one {i : ι} (hi : 0 < A.base i) : A.ratio i 1 = 1 :=
  div_self hi.ne'

theorem gain_one {i : ι} (hi : 0 < A.base i) (H : ℕ) : A.gain H i 1 = 1 := by
  simp [gain, A.ratio_one hi]

/-- At the joint maximum the single-column tests also hold for either colour. -/
structure Maximal (H : ℕ) (X : Finset ι) (μ : ι → ℝ) : Prop where
  pow_pos : 0 < H
  exponent : 0 < h
  nonneg : ∀ j, 0 ≤ A.ν j
  unit : ∑ j ∈ A.Y, A.ν j = 1
  row_nn : ∀ i, 0 ≤ μ i
  row_unit : ∑ i ∈ X, μ i = 1
  active : ∀ i ∈ X, 0 < μ i → 0 < A.base i
  free : ∀ f : ι → ℝ, (∀ j, 0 ≤ f j) →
    ∑ i ∈ X, μ i * A.gain H i f ≤ A.cost f ^ H

variable {A}

theorem Maximal.power (o : A.Maximal H X μ) (f : ι → ℝ) :
    (∑ i ∈ X, μ i * A.ratio i f) ≤ ∑ i ∈ X, μ i * max (A.ratio i f) 0 ∧
    (∑ i ∈ X, μ i * max (A.ratio i f) 0) ^ H ≤ ∑ i ∈ X, μ i * A.gain H i f := by
  refine ⟨sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left ..) (o.row_nn i), ?_⟩
  have hp : 1 ≤ (H : ℝ) := by exact_mod_cast o.pow_pos
  have hh := (convexOn_rpow hp).map_sum_le (p := fun i ↦ max (A.ratio i f) 0)
    (fun i _ ↦ o.row_nn i) o.row_unit (fun _ _ ↦ le_max_right ..)
  simpa only [gain, smul_eq_mul, Real.rpow_natCast] using hh

theorem Maximal.linear (o : A.Maximal H X μ) {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ X, μ i * A.ratio i f ≤ A.cost f := by
  obtain ⟨h₁, h₂⟩ := o.power f
  exact h₁.trans (le_of_pow_le_pow_left₀ o.pow_pos.ne' (A.cost_nn o.nonneg hf)
    (h₂.trans (o.free f hf)))

private lemma Maximal.column (o : A.Maximal H X μ) {j : ι} (hj : j ∈ A.Y) :
    ∑ i ∈ X, μ i * (A.ν j ^ h * (link A.G i j - A.d) / A.base i) = A.ν j := by
  suffices hh : ∑ i ∈ X, μ i * (A.ν j ^ h * (link A.G i j - A.d) / A.base i) =
      1 * A.ν j by simpa using hh
  refine marginal o.exponent fun x hx ↦ ?_
  let f (y : ι) := if y = j then x ^ h else 1
  have hf (y : ι) : 0 ≤ f y := by unfold f; split <;> positivity
  have he : A.cost f = (1 + (x - 1) * A.ν j) ^ h := by
    unfold cost
    congr 1
    calc
      _ = ∑ y ∈ A.Y, (A.ν y + if y = j then (x - 1) * A.ν y else 0) := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y = j <;> simp [f, hy, Real.rpow_rpow_inv hx.le o.exponent.ne']
        ring
      _ = _ := by simp [sum_add_distrib, o.unit, hj]
  have hr (i : ι) : A.raw i f = A.base i +
      (x ^ h - 1) * (A.ν j ^ h * (link A.G i j - A.d)) := by
    let u y := A.ν y ^ h * (link A.G i y - A.d)
    calc
      _ = ∑ y ∈ A.Y, (u y + if y = j then (x ^ h - 1) * u y else 0) := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y = j <;> simp [u, f, hy]
        ring
      _ = _ := by simp [sum_add_distrib, hj, base, raw, u]
  rw [one_mul, ← he]
  refine le_trans (le_of_eq ?_) (o.linear hf)
  nth_rw 1 [← o.row_unit]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  have ha := o.active i hi hp
  rw [ratio, hr]
  field_simp

/-- The expected relative change is exactly the column average, for every tilt. -/
theorem Maximal.marginal (o : A.Maximal H X μ) (f : ι → ℝ) :
    ∑ i ∈ X, μ i * A.ratio i f = ∑ j ∈ A.Y, A.ν j * f j := by
  simp only [ratio, raw, sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  conv_rhs => lhs; rw [← o.column hj]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Indicator used to delete columns. -/
def cut (T : Finset ι) (j : ι) : ℝ := if j ∈ T then 1 else 0

theorem cut_nn (T : Finset ι) (j : ι) : 0 ≤ cut T j := by unfold cut; split <;> norm_num

theorem cut_mean {T : Finset ι} (ht : T ⊆ A.Y) :
    ∑ j ∈ A.Y, A.ν j * cut T j = ∑ j ∈ T, A.ν j := by
  simp [cut, sum_ite_mem, inter_eq_right.mpr ht]

theorem cut_cost {T : Finset ι} (hh : 0 < h) (ht : T ⊆ A.Y) :
    A.cost (cut T) = (∑ j ∈ T, A.ν j) ^ h := by
  simp [cost, cut, ite_pow, Real.zero_rpow (inv_pos.mpr hh).ne', sum_ite_mem, inter_eq_right.mpr ht]

theorem Maximal.cut_lower (o : A.Maximal H X μ) {T : Finset ι} (ht : T ⊆ A.Y) :
    (∑ j ∈ T, A.ν j) ^ H ≤ ∑ i ∈ X, μ i * A.gain H i (cut T) := by
  obtain ⟨hl, hr⟩ := o.power (cut T)
  rw [o.marginal, cut_mean ht] at hl
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ ↦ o.nonneg i) hl H).trans hr

theorem Maximal.spread (o : A.Maximal H X μ) {a η : ℝ} (hh : h < 1)
    (he : 2 * a * (1 - h) * H = η)
    (hd : ∀ T ⊆ A.Y, (A.Y.card : ℝ) ^ η * (∑ i ∈ X, μ i * A.gain H i (cut T)) ≤
      (T.card : ℝ) ^ η * A.cost (cut T) ^ H) :
    Spread A.ν A.Y a := by
  intro T ht
  let m := ∑ j ∈ T, A.ν j
  have hm : 0 ≤ m := sum_nonneg fun j _ ↦ o.nonneg j
  have hc := (mul_le_mul_of_nonneg_left (o.cut_lower ht)
    (show 0 ≤ (A.Y.card : ℝ) ^ η by positivity)).trans (hd T ht)
  rw [cut_cost o.exponent ht] at hc
  have he' (n : ℕ) : (n : ℝ) ^ η = (((n : ℝ) ^ (2 * a)) ^ (1 - h)) ^ H := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity), he]
  rw [he', he', ← mul_pow, ← mul_pow] at hc
  have hr := le_of_pow_le_pow_left₀ o.pow_pos.ne'
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hm h)) hc
  have hs : ((A.Y.card : ℝ) ^ (2 * a)) ^ (1 - h) * m ≤
      ((T.card : ℝ) ^ (2 * a)) ^ (1 - h) * m ^ h := hr
  apply power_cancel (s := h) (mul_nonneg (Real.rpow_nonneg (by positivity) _) hm)
    (Real.rpow_nonneg (by positivity) _) hh
  have hy : 0 < (A.Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
      rw [o.unit]; norm_num)
    exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
  have hy' := Real.rpow_pos_of_pos hy (2 * a)
  have hu := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hy'.le h)
  rw [← mul_assoc, ← Real.rpow_add hy', add_sub_cancel, Real.rpow_one] at hu
  rw [Real.mul_rpow hy'.le hm]
  exact hu.trans_eq (by ring)

end Layer

end DiagonalRamseyImpl.Push
