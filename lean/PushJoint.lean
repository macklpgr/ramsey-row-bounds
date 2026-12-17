/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushTiltCosts

/-!
# Homogeneity of the joint score

Both column measures are optimized together. Their supports may overlap,
and either column set may also overlap the active rows.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {h h' D : ℝ} {H : ℕ} {X Y : Finset ι}
    {A : Layer ι h} {B : Layer ι h'}

namespace Layer

variable (A : Layer ι h)

def onSet (T : Finset ι) : Layer ι h := {A with Y := T}
def weight (w : ι → ℝ) : Layer ι h := {A with ν := w}
def norm (H : ℕ) (w : ι → ℝ) := ((∑ i ∈ A.Y, w i) ^ h) ^ H

theorem norm_nn (H : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ A.norm H w :=
  pow_nonneg (Real.rpow_nonneg (sum_nonneg fun i _ ↦ hw i) _) _

theorem hom (H : ℕ) (i : ι) {α w : ι → ℝ} (hn : ∀ j, 0 ≤ w j)
    (hu : α ∈ simplex A.Y) (he : ∀ j ∈ A.Y, w j = (∑ u ∈ A.Y, w u) * α j) :
    (A.weight w).part H i = (A.weight α).part H i * A.norm H w := by
  have hp := sum_nonneg (s := A.Y) fun j _ ↦ hn j
  have hc : (A.weight w).base i =
      (A.weight α).base i * (∑ u ∈ A.Y, w u) ^ h := by
    simp only [base, raw, weight, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [he j hj, Real.mul_rpow hp (hu.1.1 j)]
    ring
  simp only [part, hc, norm, ← mul_pow, max_mul_of_nonneg _ _ (Real.rpow_nonneg hp h), zero_mul]

theorem empty_part (hh : 0 < H) (hy : A.Y = ∅) (i : ι) : A.part H i = 0 := by
  simp [part, base, raw, hy, zero_pow hh.ne']

theorem base_pos (hh : 0 < H) {i : ι} (hp : 0 < A.part H i) : 0 < A.base i := by
  by_contra! h
  simp [part, max_eq_right h, zero_pow hh.ne'] at hp

end Layer

def value (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') :=
  ∑ i ∈ X, A.part H i * B.part H i

def rows (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (i : ι) :=
  A.part H i * B.part H i / value H X A B

theorem value_swap (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') :
    value H X A B = value H X B A :=
  sum_congr rfl fun _ _ ↦ mul_comm ..

theorem rows_swap (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') :
    rows H X A B = rows H X B A := by
  ext i
  rw [rows, rows, value_swap, mul_comm]

/-- The induction hypothesis at arbitrary nonnegative column weights. -/
def Joint (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (D : ℝ) : Prop :=
  ∀ α β : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) →
    value H X (A.weight α) (B.weight β) ≤ D * A.norm H α * B.norm H β

theorem Joint.swap (hj : Joint H X A B D) : Joint H X B A D := by
  intro α β ha hb
  rw [value_swap, mul_right_comm]
  exact hj β α hb ha

theorem Joint.mono {E : ℝ} (hj : Joint H X A B D) (he : D ≤ E) : Joint H X A B E := by
  intro α β ha hb
  exact (hj α β ha hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (A.norm_nn H ha)) (B.norm_nn H hb))

/-- A maximizing pair with a strictly positive score. -/
structure Winner (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') : Prop where
  power : 0 < H
  left : 0 < h
  right : 0 < h'
  unitA : A.ν ∈ simplex A.Y
  unitB : B.ν ∈ simplex B.Y
  pos : 0 < value H X A B
  max : Joint H X A B (value H X A B)

/-- A failure has nonempty column sets and can be witnessed by a maximum. -/
theorem failed_joint [Fintype ι] (hH : 0 < H) (ha : 0 < h) (hb : 0 < h')
    (hd : 0 ≤ D) (hf : ¬ Joint H X A B D) :
    A.Y.Nonempty ∧ B.Y.Nonempty ∧ ∃ α β, Winner H X (A.weight α) (B.weight β) ∧
      D < value H X (A.weight α) (B.weight β) := by
  have hn : ∀ u v : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      0 ≤ D * A.norm H u * B.norm H v :=
    fun _ _ hu hv ↦ mul_nonneg (mul_nonneg hd (A.norm_nn H hu)) (B.norm_nn H hv)
  have hy : A.Y.Nonempty := by
    by_contra! he
    apply hf
    intro u v hu hv
    refine le_trans (le_of_eq ?_) (hn u v hu hv)
    exact sum_eq_zero fun i _ ↦ by rw [(A.weight u).empty_part hH he, zero_mul]
  have hz : B.Y.Nonempty := by
    by_contra! he
    apply hf
    intro u v hu hv
    refine le_trans (le_of_eq ?_) (hn u v hu hv)
    exact sum_eq_zero fun i _ ↦ by rw [(B.weight v).empty_part hH he, mul_zero]
  have hc : Continuous (fun t : (ι → ℝ) × (ι → ℝ) ↦
      value H X (A.weight t.1) (B.weight t.2)) := by
    simp only [value, Layer.part, Layer.base, Layer.raw, Layer.weight, Pi.one_apply, mul_one]
    fun_prop (disch := first | exact Or.inr ha.le | exact Or.inr hb.le)
  obtain ⟨⟨α, β⟩, ⟨hα, hβ⟩, ht⟩ := ((simplex_compact A.Y).prod (simplex_compact B.Y)).exists_isMaxOn
    ((simplex_nonempty hy).prod (simplex_nonempty hz)) hc.continuousOn
  have hm : Joint H X A B (value H X (A.weight α) (B.weight β)) := by
    intro u v hu hv
    obtain ⟨f, h₁, e₁⟩ := normalize hy hu
    obtain ⟨g, h₂, e₂⟩ := normalize hz hv
    have he : value H X (A.weight f) (B.weight g) ≤ value H X (A.weight α) (B.weight β) :=
      ht (a := (f,g)) ⟨h₁, h₂⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (A.norm_nn H hu)) (B.norm_nn H hv))
    simp only [value, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [A.hom H i hu h₁ e₁, B.hom H i hv h₂ e₂]
    ring
  have hh : D < value H X (A.weight α) (B.weight β) :=
    lt_of_not_ge fun h ↦ hf (hm.mono h)
  exact ⟨hy, hz, α, β, ⟨hH, ha, hb, hα, hβ, hd.trans_lt hh, hm⟩, hh⟩

namespace Winner

variable (o : Winner H X A B)

include o

theorem swap : Winner H X B A := by
  have he := value_swap H X B A
  exact ⟨o.power, o.right, o.left, o.unitB, o.unitA, he.symm ▸ o.pos, he.symm ▸ o.max.swap⟩

theorem nn (i : ι) : 0 ≤ A.ν i := o.unitA.1.1 i
theorem unit : ∑ i ∈ A.Y, A.ν i = 1 := o.unitA.2
theorem row_nn (i : ι) : 0 ≤ rows H X A B i :=
  div_nonneg (mul_nonneg (A.part_nn ..) (B.part_nn ..)) o.pos.le

theorem row_unit : ∑ i ∈ X, rows H X A B i = 1 := by
  simp only [rows, ← sum_div]
  exact div_self o.pos.ne'

theorem active {i : ι} (hi : 0 < rows H X A B i) : 0 < A.base i := by
  have hh := (lt_div_iff₀ o.pos).mp hi
  rw [zero_mul] at hh
  exact A.base_pos o.power (pos_of_mul_pos_left hh (B.part_nn ..))

end Winner

end DiagonalRamseyImpl.Push
