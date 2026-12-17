/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import DiagonalRamseyImpl.Graph
public import DiagonalRamseyImpl.Powers

/-!
# Gram kernels for two simultaneous sets of columns

The red and blue common-neighbour matrices are Gram matrices. Their
entrywise products have nonnegative quadratic forms. We use mixed products
of all orders after bringing each layer to a common row scale.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology

variable {ι : Type} {S : Finset ι}

/-- Positivity of the quadratic form on a finite set. -/
def Positive (S : Finset ι) (K : ι → ι → ℝ) : Prop :=
  ∀ f : ι → ℝ, 0 ≤ ∑ v ∈ S, ∑ i ∈ S, f v * f i * K v i

/-- A kernel that preserves positivity under entrywise multiplication. -/
structure Kernel (S : Finset ι) (K : ι → ι → ℝ) : Prop where
  schur : ∀ {A : ι → ι → ℝ}, Positive S A → Positive S (fun v i ↦ K v i * A v i)

theorem Kernel.positive {K : ι → ι → ℝ} (h : Kernel S K) : Positive S K := by
  have one : Positive S (fun _ _ ↦ 1) := by
    intro f
    simp_rw [mul_one, ← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  simpa only [mul_one] using h.schur one

theorem kernel_of_gram {κ : Type} (Y : Finset κ) {ν : κ → ℝ}
    (hn : ∀ y, 0 ≤ ν y) (e : ι → κ → ℝ) :
    Kernel S (fun v i ↦ ∑ y ∈ Y, ν y * e v y * e i y) := by
  constructor
  intro A h f
  simp_rw [sum_mul, mul_sum]
  conv_rhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro y _
  refine (mul_nonneg (hn y) (h (fun v ↦ f v * e v y))).trans_eq ?_
  simp_rw [mul_sum]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by ring

theorem Kernel.scale {K : ι → ι → ℝ} (h : Kernel S K) {c : ℝ} (hc : 0 ≤ c) :
    Kernel S (fun v i ↦ K v i * c) := by
  constructor
  intro A hA f
  refine (mul_nonneg (h.schur hA f) hc).trans_eq ?_
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem Kernel.add {K R : ι → ι → ℝ} (h : Kernel S K) (hr : Kernel S R) :
    Kernel S (fun v i ↦ K v i + R v i) := by
  constructor
  intro A hA f
  simpa only [add_mul, mul_add, sum_add_distrib] using add_nonneg (h.schur hA f) (hr.schur hA f)

theorem Kernel.pow {K : ι → ι → ℝ} (h : Kernel S K) (n : ℕ) :
    Kernel S (fun v i ↦ K v i ^ n) := by
  induction n with
  | zero =>
    constructor
    intro A hA
    simpa only [pow_zero, one_mul] using hA
  | succ n ih =>
    constructor
    intro A hA
    simpa only [pow_succ, mul_assoc] using ih.schur (h.schur hA)

/-- Coefficients of the polynomial used to compare one pair of moves. -/
structure Profile where
  z : ℚ
  C : ℚ
  A : ℚ
  B : ℚ
  w : ℚ
  A' : ℚ
  D : ℚ
  r : ℚ
  T : ℚ

namespace Profile

def factor (P : Profile) (s : ℝ) : ℝ := P.B * (1 + P.w * s) ^ 16 + P.D

def basePoly (P : Profile) (x y : ℝ) : ℝ := P.A * x + P.A' * y + P.factor (x + y) * (x * y)

def poly (P : Profile) (x y : ℝ) : ℝ :=
  P.basePoly x y - 0.0036 * (x-y)^2 + (P.T : ℝ) * (x^2-y^2)

/-- The other move reverses the order of the variables. Its partial tilt
and multiplier can be chosen independently. -/
def turn (P : Profile) (z r : ℚ) : Profile :=
  ⟨z, P.C, P.A', P.B, P.w, P.A, P.D, r, -P.T⟩

theorem poly_swap (P : Profile) (z r : ℚ) (x y : ℝ) : P.poly x y = (P.turn z r).poly y x := by
  simp only [poly, basePoly, factor, turn, Rat.cast_neg]
  rw [add_comm y x]
  ring


end Profile
end DiagonalRamseyImpl.Push
