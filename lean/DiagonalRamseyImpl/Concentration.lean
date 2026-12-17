module

public import DiagonalRamseyImpl.Game

/-!
# Changing the row exponent during clique descent

At the new optimum test the *previous* estimate on any subset of the rows,
with row probabilities raised to the ratio of the two exponents. The marginal
identity turns the result into a mass bound. This comparison is available on
every pair of sets occurring in the induction.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset

variable {ι : Type} {G : SimpleGraph ι} {X Y S : Finset ι}
  {μ ν : ι → ℝ} {d s s₀ h L η : ℝ}

private theorem power_compare (hn : ∀ i, 0 ≤ μ i) (hs : 0 < s) (h₀ : s < s₀)
    (S : Finset ι) :
    (∑ i ∈ S, μ i ^ (s / s₀)) ^ s₀ ≤
      (S.card : ℝ) ^ (s₀ - s) * (∑ i ∈ S, μ i) ^ s := by
  have hp := hs.trans h₀
  have hs' := div_pos hs hp
  have hd := (div_le_one hp).mpr h₀.le
  have ht := sum_powers S hn hs' hd
  have hu := Real.rpow_le_rpow
    (sum_nonneg (s := S) fun i _ ↦ Real.rpow_nonneg (hn i) (s / s₀)) ht hp.le
  have hm := sum_nonneg (s := S) fun i _ ↦ hn i
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hm,
    sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'] at hu

/-- Control concentration on a set by using an estimate with a larger
row exponent on the same board. -/
theorem Optimum.small_mass (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hs' : s < 1) (h₀ : s < s₀) (hS : S ⊆ X) (hL : 0 ≤ L) (hη : 0 < η)
    (hp : 0 < score G d s h μ ν X Y) (old : MatrixBound G d s₀ h S Y L)
    (gap : L * (S.card : ℝ) ^ (s₀ - s) ≤ score G d s h μ ν X Y * η ^ (1 - s)) :
    ∑ i ∈ S, μ i ≤ η := by
  have hp₀ := hs.trans h₀
  have ht := old (fun i ↦ μ i ^ (s / s₀)) ν
    (fun i ↦ Real.rpow_nonneg (o.row_nn i) _) o.col_nn
  have he : score G d s₀ h (fun i ↦ μ i ^ (s / s₀)) ν S Y = score G d s h μ ν S Y := by
    unfold score
    simp only [← Real.rpow_mul (o.row_nn _), div_mul_cancel₀ _ hp₀.ne']
  rw [o.cols, Real.one_rpow, mul_one, he, o.row_score hs hS] at ht
  have hm := sum_nonneg (s := S) fun i _ ↦ o.row_nn i
  apply power_cancel hm hη.le hs'
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine ht.trans ((mul_le_mul_of_nonneg_left (power_compare o.row_nn hs h₀ S) hL).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right gap (Real.rpow_nonneg hm s)

/-- Compare the two affine costs. The arbitrary constant saving in the old
estimate pays for the desired mass cap `η`. -/
theorem allowance_compare {w w₀ e u v a b a₀ b₀ c j C : ℝ} {k m l : ℕ}
    (hw : w₀ < w) (he : 0 < e) (hη : 0 < η)
    (ha : a₀ + (w - w₀) * u ≤ a) (hb : b₀ + (w - w₀) * v ≤ b)
    (hc : (S.card : ℝ) ≤ exp (u * k + v * m + C)) :
    allowance e j a₀ b₀ c ((1 + w₀) * C - (L - w * log η)) k m l Y *
        (S.card : ℝ) ^ (1 - e * w₀ - (1 - e * w)) ≤
      allowance e j a b c ((1 + w) * C - L) k m l Y * η ^ (1 - (1 - e * w)) := by
  have ht : 0 < 1 - e * w₀ - (1 - e * w) := by nlinarith
  unfold allowance
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, mul_right_comm _ ((Y.card : ℝ) ^ _) (η ^ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc ht.le)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_mul, Real.rpow_def_of_pos hη, ← exp_add, ← exp_add, exp_le_exp]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)) he.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)) he.le]

/-- At every state, either the current inequality holds, or there is a pivot
above the new cutoff. The blue and red moves may thus be interleaved freely. -/
theorem raised_pivots [DecidableEq ι] {w w₀ e u v a b a₀ b₀ c j C Q r : ℝ}
    (hw : w₀ < w) (he : 0 < e) (hs : 0 < 1 - e * w) (hw' : 0 < w)
    (hη : 0 < η) (hη' : η < 1) (hr : r < 1) (hQ : Q ≤ (1 - η) * (1 - r))
    (ha : a₀ + (w - w₀) * u ≤ a) (hb : b₀ + (w - w₀) * v ≤ b)
    (old : ∀ (X Y : Finset ι) (k m l : ℕ), Game G X Y k m l →
      MatrixBound G d (1 - e * w₀) (1 - e * j) X Y
        (allowance e j a₀ b₀ c ((1 + w₀) * C - (L - w * log η)) k m l Y))
    (internal : ∀ (S : Finset ι) (k m : ℕ), Avoid G S k → Avoid Gᶜ S m → Dense G S r →
      (S.card : ℝ) ≤ exp (u * k + v * m + C)) :
    Pivots G d j e w a b c ((1 + w) * C - L) Q := by
  intro X Y k m l μ ν g o hf
  apply exists_pivot o.row_nn o.rows hr hη' hQ
  intro S hS hd
  have hx := internal S k m (g.red.mono (hS.trans subset_union_left)) (g.blueX.mono hS) hd
  have ht := old S Y k m l (g.restrict hS Subset.rfl)
  have hl : ∀ a b c D : ℝ, 0 ≤ allowance e j a b c D k m l Y := fun _ _ _ _ ↦
    mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by positivity) _)
  refine o.small_mass hs (by nlinarith) (sub_lt_sub_left (mul_lt_mul_of_pos_left hw he) _)
    hS (hl _ _ _ _) hη ((hl _ _ _ _).trans_lt hf) ht ?_
  exact (allowance_compare hw he hη ha hb hx).trans
    (mul_le_mul_of_nonneg_right hf.le (Real.rpow_nonneg hη.le _))

end DiagonalRamseyImpl
