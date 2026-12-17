/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushJoint

/-!
# Perturbations of either column measure

The same estimate applies when restricting the rows, restricting one
column set, or merely testing arbitrary weights at the maximum.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {h h' D : ℝ} {H : ℕ} {X Y S T U : Finset ι}
    {A : Layer ι h} {B : Layer ι h'} {f g : ι → ℝ}

namespace Layer

variable (A : Layer ι h)

/-- The new measure whose powered weights are multiplied by `f`. -/
def test (f : ι → ℝ) (i : ι) := A.ν i * f i ^ h⁻¹

def SupportedOn (T : Finset ι) (f : ι → ℝ) :=
  T ⊆ A.Y ∧ ∀ j ∈ A.Y, j ∉ T → f j = 0

theorem all (f : ι → ℝ) : A.SupportedOn A.Y f := ⟨Subset.rfl, fun _ hj h ↦ False.elim (h hj)⟩

theorem restrict (ht : T ⊆ A.Y) : A.SupportedOn T (cut T) :=
  ⟨ht, fun _ _ h ↦ by simp [cut, h]⟩

theorem restrict_nb (v : ι) : A.SupportedOn (nb A.G A.Y v) (A.tilt v 1) := by
  refine ⟨nb_sub, fun j hj h ↦ ?_⟩
  have hn : ¬ A.G.Adj v j := fun ha ↦ h (mem_nb.mpr ⟨hj, ha⟩)
  simp [tilt, centered, link, hn]

theorem test_nn (hn : ∀ i, 0 ≤ A.ν i) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    0 ≤ A.test f i := mul_nonneg (hn i) (Real.rpow_nonneg (hf i) _)

theorem test_norm (hh : 0 < h) (hs : A.SupportedOn T f) :
    (A.onSet T).norm H (A.test f) = A.cost f ^ H := by
  simp only [norm, onSet, cost, test]
  rw [sum_subset hs.1 (fun j hj h ↦ by
    rw [hs.2 j hj h, Real.zero_rpow (inv_pos.mpr hh).ne', mul_zero])]

theorem test_base (hh : 0 < h) (hn : ∀ i, 0 ≤ A.ν i) (hf : ∀ i, 0 ≤ f i)
    (hs : A.SupportedOn T f) (i : ι) :
    ((A.onSet T).weight (A.test f)).base i = A.raw i f := by
  simp only [base, raw, weight, onSet, Pi.one_apply, mul_one, test]
  rw [← sum_subset hs.1 (f := fun j ↦ A.ν j ^ h * (link A.G i j - A.d) * f j)
    (fun j hj h ↦ by rw [hs.2 j hj h, mul_zero])]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.mul_rpow (hn j) (Real.rpow_nonneg (hf j) _),
    Real.rpow_inv_rpow (hf j) hh.ne']
  ring

theorem test_part (hh : 0 < h) (hn : ∀ i, 0 ≤ A.ν i) (hf : ∀ i, 0 ≤ f i)
    (hs : A.SupportedOn T f) {i : ι} (hi : 0 < A.base i) :
    A.part H i * A.gain H i f = ((A.onSet T).weight (A.test f)).part H i := by
  rw [part, part, gain, A.test_base hh hn hf hs, max_eq_left hi.le, ← mul_pow,
    mul_max_of_nonneg _ _ hi.le, mul_zero, ratio, mul_div_cancel₀ _ hi.ne']

theorem part_bound (hd : 0 ≤ A.d) (hh : 0 < h) (hh' : h ≤ 1) (H : ℕ)
    (i : ι) {w : ι → ℝ} (hn : ∀ j, 0 ≤ w j) :
    (A.weight w).part H i ≤ (A.Y.card : ℝ) ^ ((1 - h) * H) * A.norm H w := by
  have hb : (A.weight w).base i ≤ ∑ j ∈ A.Y, w j ^ h := by
    simp only [base, raw, weight, Pi.one_apply, mul_one]
    exact sum_le_sum fun j _ ↦ mul_le_of_le_one_right (Real.rpow_nonneg (hn j) _)
      ((sub_le_self _ hd).trans (link_le ..))
  rw [Real.rpow_mul_natCast (by positivity), norm, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right ..) (max_le (hb.trans (sum_powers _ hn hh hh'))
    (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (sum_nonneg fun j _ ↦ hn j) _))) _

end Layer

theorem singleton_joint (ha : 0 ≤ A.d) (hb : 0 ≤ B.d) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 < h') (hk' : h' ≤ 1) (v : ι) :
    Joint H {v} A B ((A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H)) := by
  intro u w hu hw
  rw [value, sum_singleton]
  refine (mul_le_mul (A.part_bound ha hh hh' H v hu) (B.part_bound hb hk hk' H v hw)
    ((B.weight w).part_nn ..)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (A.norm_nn H hu))).trans_eq ?_
  ring

namespace Winner

variable (o : Winner H X A B)
include o

/-- A smaller score at a child state gives a bound for the product of
the original rows' gains. Inactive rows cost nothing on the left. -/
theorem perturb (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf' : A.SupportedOn T f) (hg' : B.SupportedOn U g)
    (hj : Joint H S (A.onSet T) (B.onSet U) (value H X A B * D)) :
    ∑ i ∈ S, rows H X A B i * (A.gain H i f * B.gain H i g) ≤
      D * A.cost f ^ H * B.cost g ^ H := by
  have hc := hj _ _ (A.test_nn o.nn hf) (B.test_nn o.swap.nn hg)
  rw [A.test_norm o.left hf', B.test_norm o.right hg'] at hc
  apply le_of_mul_le_mul_left _ o.pos
  rw [← mul_assoc, ← mul_assoc, mul_sum]
  refine le_trans ?_ hc
  refine sum_le_sum fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, mul_zero]
    exact mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..)
  have hp' : 0 < rows H X B A i := by rw [rows_swap]; exact hp
  rw [← A.test_part o.left o.nn hf hf' (o.active hp),
    ← B.test_part o.right o.swap.nn hg hg' (o.swap.active hp'), ← mul_assoc,
    rows, mul_div_cancel₀ _ o.pos.ne']
  exact le_of_eq (by ring)

theorem free (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ X, rows H X A B i * (A.gain H i f * B.gain H i g) ≤
      A.cost f ^ H * B.cost g ^ H := by
  have he := o.perturb (D := 1) hf hg (A.all f) (B.all g) (by rw [mul_one]; exact o.max)
  simpa only [one_mul] using he

theorem solo (hf : ∀ i, 0 ≤ f i)
    (hf' : A.SupportedOn T f)
    (hj : Joint H X (A.onSet T) B (value H X A B * D)) :
    ∑ i ∈ X, rows H X A B i * A.gain H i f ≤ D * A.cost f ^ H := by
  have he := o.perturb hf (g := 1) (fun _ ↦ zero_le_one) hf' (B.all 1) hj
  rw [B.cost_one o.swap.unit, one_pow, mul_one] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  rw [rows_swap] at hp
  rw [B.gain_one (o.swap.active hp), mul_one]

theorem maximal : A.Maximal H X (rows H X A B) := by
  refine ⟨o.power, o.left, o.nn, o.unit, o.row_nn, o.row_unit, fun _ _ hp ↦ o.active hp, ?_⟩
  intro f hf
  simpa only [one_mul] using o.solo (D := 1) hf (A.all f) (by rw [mul_one]; exact o.max)

end Winner

end DiagonalRamseyImpl.Push
