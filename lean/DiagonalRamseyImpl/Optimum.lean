module

public import DiagonalRamseyImpl.Graph
public import DiagonalRamseyImpl.Powers

/-!
# Maximizing a signed incidence functional

The two vertex sets may overlap. Only the row and column sums of a maximizing
matrix are asserted to be positive on the corresponding supports.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Finset Real

variable {ι : Type} {G : SimpleGraph ι} {X Y S : Finset ι}
  {d s h : ℝ} {μ ν : ι → ℝ}

/-- The entries are signed. We optimize with probabilities before taking powers. -/
def score (G : SimpleGraph ι) (d s h : ℝ) (μ ν : ι → ℝ) (X Y : Finset ι) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, μ i ^ s * ν j ^ h * (link G i j - d)

theorem score_swap : score G d s h μ ν X Y = score G d h s ν μ Y X := by
  unfold score
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by
    rw [link_symm G i j, mul_comm (μ i ^ s)]

theorem score_partition {v : ι} (hv : v ∈ X) :
    score G d s h μ ν (nb G X v) Y + score G d s h μ ν (nb Gᶜ X v) Y +
      score G d s h μ ν {v} Y = score G d s h μ ν X Y := by
  unfold score
  rw [sum_singleton]
  exact sum_nb _ hv _

/-- A probability vector on a finite set. Values off the set do not matter. -/
def simplex (X : Finset ι) : Set (ι → ℝ) :=
  Set.Icc (fun _ ↦ 0) (fun _ ↦ 1) ∩ {μ | ∑ i ∈ X, μ i = 1}

theorem simplex_nonempty (hX : X.Nonempty) : (simplex X).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := hX
  refine ⟨fun j ↦ if i = j then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j; change (0 : ℝ) ≤ if i = j then 1 else 0; split <;> simp
  · intro j; change (if i = j then 1 else 0) ≤ (1 : ℝ); split <;> simp
  · change (∑ j ∈ X, if i = j then (1 : ℝ) else 0) = 1
    simp [hi]

theorem simplex_compact [Fintype ι] (X : Finset ι) : IsCompact (simplex X) := by
  unfold simplex
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum X
    (fun i _ ↦ continuous_apply i)) continuous_const)

/-- Normalization including zero total mass. -/
theorem normalize (hX : X.Nonempty) (hm : ∀ i, 0 ≤ μ i) :
    ∃ α ∈ simplex X, ∀ i ∈ X, μ i = (∑ j ∈ X, μ j) * α i := by
  classical
  rcases (sum_nonneg (s := X) fun i _ ↦ hm i).eq_or_lt with hz | hp
  · obtain ⟨α, ha⟩ := simplex_nonempty hX
    refine ⟨α, ha, fun i hi ↦ ?_⟩
    rw [← hz, zero_mul]
    exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ hm j).mp hz.symm i hi
  let α := fun i ↦ if i ∈ X then μ i / (∑ j ∈ X, μ j) else 0
  have he (i : ι) (hi : i ∈ X) : α i = μ i / (∑ j ∈ X, μ j) := by simp [α, hi]
  refine ⟨α, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    change 0 ≤ α i
    unfold α
    split
    · exact div_nonneg (hm i) hp.le
    · exact le_rfl
  · intro i
    change α i ≤ 1
    unfold α
    split
    · exact (div_le_one hp).mpr (single_le_sum (fun j _ ↦ hm j) (by assumption))
    · exact zero_le_one
  · change ∑ i ∈ X, α i = 1
    rw [sum_congr rfl he, ← sum_div, div_self hp.ne']
  · intro i hi
    rw [he i hi, mul_div_cancel₀ _ hp.ne']

/-- The maximum is recorded in homogeneous form for use with arbitrary test weights. -/
structure Optimum (G : SimpleGraph ι) (d s h : ℝ) (μ ν : ι → ℝ) (X Y : Finset ι) : Prop where
  row : μ ∈ simplex X
  col : ν ∈ simplex Y
  bound : ∀ α β : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
    score G d s h α β X Y ≤ score G d s h μ ν X Y * (∑ i ∈ X, α i) ^ s * (∑ j ∈ Y, β j) ^ h

theorem optimum_exists [Fintype ι] (G : SimpleGraph ι) (d : ℝ) (hs : 0 < s) (hh : 0 < h)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ μ ν, Optimum G d s h μ ν X Y := by
  have hc : Continuous (fun t : (ι → ℝ) × (ι → ℝ) ↦ score G d s h t.1 t.2 X Y) := by
    unfold score
    fun_prop (disch := first | exact Or.inr hs.le | exact Or.inr hh.le)
  obtain ⟨⟨μ, ν⟩, ⟨hμ, hν⟩, he⟩ := ((simplex_compact X).prod (simplex_compact Y)).exists_isMaxOn
    ((simplex_nonempty hX).prod (simplex_nonempty hY)) hc.continuousOn
  refine ⟨μ, ν, hμ, hν, fun α β ha hb ↦ ?_⟩
  obtain ⟨u, hu, eu⟩ := normalize hX ha
  obtain ⟨v, hv, ev⟩ := normalize hY hb
  have he' : score G d s h u v X Y ≤ score G d s h μ ν X Y := he (a := (u,v)) ⟨hu, hv⟩
  have hx := sum_nonneg (s := X) fun i _ ↦ ha i
  have hy := sum_nonneg (s := Y) fun j _ ↦ hb j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hx s)) (Real.rpow_nonneg hy h))
  unfold score
  simp only [sum_mul]
  refine le_of_eq (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_)
  rw [eu i hi, ev j hj, Real.mul_rpow hx (hu.1.1 i), Real.mul_rpow hy (hv.1.1 j)]
  ring

section Scaling

variable [DecidableEq ι]

/-- Multiply by `a` inside the test set and by `b` outside. -/
def scaleOn (μ : ι → ℝ) (S : Finset ι) (a b : ℝ) (i : ι) : ℝ :=
  (if i ∈ S then a else b) * μ i

theorem scaleOn_nn {a b : ℝ} (hn : ∀ i, 0 ≤ μ i) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) :
    0 ≤ scaleOn μ S a b i := mul_nonneg (by split <;> assumption) (hn i)

private theorem sum_scale (hS : S ⊆ X) (f : ι → ℝ) (a b : ℝ) :
    ∑ i ∈ X, (if i ∈ S then a else b) * f i =
      b * ∑ i ∈ X, f i + (a - b) * ∑ i ∈ S, f i := by
  have ht : ∑ i ∈ S, f i = ∑ i ∈ X, if i ∈ S then f i else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr hS]
  rw [ht, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by split <;> ring

theorem scaleOn_sum (hS : S ⊆ X) (a b : ℝ) :
    ∑ i ∈ X, scaleOn μ S a b i = b * ∑ i ∈ X, μ i + (a - b) * ∑ i ∈ S, μ i :=
  sum_scale hS μ a b

theorem scaleOn_score {a b : ℝ} (hS : S ⊆ X) (hn : ∀ i, 0 ≤ μ i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    score G d s h (scaleOn μ S a b) ν X Y =
      b ^ s * score G d s h μ ν X Y + (a ^ s - b ^ s) * score G d s h μ ν S Y := by
  unfold score
  rw [← sum_scale hS _ (a ^ s) (b ^ s)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [scaleOn, hi, Real.mul_rpow ha (hn i)]
    ring
  · simp [scaleOn, hi, Real.mul_rpow hb (hn i)]
    ring

end Scaling

namespace Optimum

variable (o : Optimum G d s h μ ν X Y)

include o

theorem row_nn (i : ι) : 0 ≤ μ i := o.row.1.1 i
theorem col_nn (i : ι) : 0 ≤ ν i := o.col.1.1 i
theorem rows : ∑ i ∈ X, μ i = 1 := o.row.2
theorem cols : ∑ i ∈ Y, ν i = 1 := o.col.2

theorem swap : Optimum G d h s ν μ Y X := by
  refine ⟨o.col, o.row, fun α β ha hb ↦ ?_⟩
  rw [score_swap, score_swap (μ := ν), mul_right_comm]
  exact o.bound _ _ hb ha

theorem row_score (hs : 0 < s) (hS : S ⊆ X) :
    score G d s h μ ν S Y = score G d s h μ ν X Y * (∑ i ∈ S, μ i) := by
  classical
  refine marginal hs fun x hx ↦ ?_
  have t := o.bound (scaleOn μ S x 1) ν (scaleOn_nn o.row_nn hx.le zero_le_one) o.col_nn
  rwa [scaleOn_score hS o.row_nn hx.le zero_le_one, Real.one_rpow, one_mul, scaleOn_sum hS,
    o.rows, one_mul, o.cols, Real.one_rpow, mul_one] at t

theorem col_score (hh : 0 < h) (hS : S ⊆ Y) :
    score G d s h μ ν X S = score G d s h μ ν X Y * (∑ i ∈ S, ν i) := by
  rw [score_swap, score_swap (X := X) (Y := Y)]
  exact o.swap.row_score hh hS

end Optimum

end DiagonalRamseyImpl
