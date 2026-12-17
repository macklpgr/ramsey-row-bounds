module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Power sums and supporting lines for the weighted Ramsey argument -/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

/-- Finite power mean inequality, including empty sets and zero masses. -/
theorem sum_powers {ι : Type} (S : Finset ι) {μ : ι → ℝ} (hn : ∀ i, 0 ≤ μ i)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∑ i ∈ S, μ i ^ s ≤ (S.card : ℝ) ^ (1 - s) * (∑ i ∈ S, μ i) ^ s := by
  have hh := Real.rpow_sum_le_const_mul_sum_rpow S (fun i ↦ μ i ^ s)
    ((one_le_inv₀ hs).mpr hs')
  simp only [abs_of_nonneg (Real.rpow_nonneg (hn _) s), Real.rpow_rpow_inv (hn _) hs.ne'] at hh
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ ↦
    Real.rpow_nonneg (hn i) s) s⁻¹) hh hs.le
  rwa [Real.rpow_inv_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hn i) s) hs.ne',
    Real.mul_rpow (by positivity) (sum_nonneg fun i _ ↦ hn i), ← Real.rpow_mul (by positivity),
    sub_mul, inv_mul_cancel₀ hs.ne', one_mul] at h

/-- A tangent at a strictly positive point controls even a zero argument. -/
theorem power_tangent {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    x ^ (1 - d) ≤ exp (-d * log y) * (x + d * (y - x)) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / y - 1 by linarith [div_nonneg hx hy.le])
    (sub_nonneg.mpr hd') (sub_le_self 1 hd)
  rw [show 1 + (x / y - 1) = x / y by ring, Real.div_rpow hx hy.le] at h
  have h' := (div_le_iff₀ (Real.rpow_pos_of_pos hy _)).mp h
  refine h'.trans_eq ?_
  rw [show (1 : ℝ) - d = 1 + -d by ring, Real.rpow_add hy, Real.rpow_one,
    Real.rpow_def_of_pos hy, mul_comm (log y)]
  field_simp
  ring

/-- Rescale the weights on a set by a factor near one. At an optimum the
contribution of that set is precisely its mass times the objective. -/
theorem marginal {s W A u : ℝ} (hs : 0 < s)
    (h : ∀ x : ℝ, 0 < x → A + (x ^ s - 1) * W ≤ A * (1 + (x - 1) * u) ^ s) :
    W = A * u := by
  let f : ℝ → ℝ := fun x ↦ A + (x ^ s - 1) * W - A * (1 + (x - 1) * u) ^ s
  have hmax : IsLocalMax f 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simpa [f] using sub_nonpos.mpr (h x hx)
  have ht := (((Real.hasDerivAt_rpow_const (x := 1) (p := s) (Or.inl one_ne_zero)).sub_const
    1).mul_const W).const_add A
  have hu := (((((hasDerivAt_id' (1 : ℝ)).sub_const 1).mul_const u).const_add 1).rpow_const
    (p := s) (Or.inl (by simp))).const_mul A
  have hz := hmax.hasDerivAt_eq_zero (ht.sub hu)
  simp only [Real.one_rpow, sub_self, zero_mul, add_zero, one_mul, mul_one] at hz
  exact mul_left_cancel₀ hs.ne' (show s * W = s * (A * u) by linarith)

/-- A strict derivative test with a one-sided conclusion. -/
theorem decreases {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  filter_upwards [self_mem_nhdsWithin, h.tendsto_slope_zero_right.eventually
    (gt_mem_nhds ha)] with t ht he
  change 0 < t at ht
  change t⁻¹ • (f (0 + t) - f 0) < (0 : ℝ) at he
  rw [smul_eq_mul, zero_add] at he
  exact sub_neg.mp (neg_of_mul_neg_right he (inv_pos.mpr ht).le)

end DiagonalRamseyImpl
