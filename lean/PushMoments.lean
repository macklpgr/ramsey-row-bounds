/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushResponse

/-!
# Moment bounds from deletion of columns

The power loss in the sizes of the column sets gives a uniform
positive moment of the rescaled density. A negative moment follows
from normalization alone.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {ν : ι → ℝ} {Y : Finset ι} {a s : ℝ}

/-- The mass of a fraction `t` of the columns is at most `t ^ (2 * a)`. -/
def Spread (ν : ι → ℝ) (Y : Finset ι) (a : ℝ) : Prop :=
  ∀ T ⊆ Y, (Y.card : ℝ) ^ (2 * a) * ∑ i ∈ T, ν i ≤ (T.card : ℝ) ^ (2 * a)

private lemma Spread.tail (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {T : Finset ι} (hT : T ⊆ Y) (hz : ∀ i ∈ T, t ≤ ((Y.card : ℝ) * ν i) ^ a) :
    t ^ 2 * ∑ i ∈ T, ν i ≤ 1 := by
  have hy : 0 < (Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
  have hc : t ^ a⁻¹ * T.card ≤ (Y.card : ℝ) := by
    calc
      _ = ∑ _ ∈ T, t ^ a⁻¹ := by simp [mul_comm]
      _ ≤ ∑ i ∈ T, (Y.card : ℝ) * ν i := by
        refine sum_le_sum fun i hi ↦ ?_
        exact (Real.rpow_le_rpow ht.le (hz i hi) (inv_nonneg.mpr ha.le)).trans_eq
          (Real.rpow_rpow_inv (mul_nonneg hy.le (hn i)) ha.ne')
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right hy.le ((mass_mono hn hT).trans_eq hw)
  have hr := Real.rpow_le_rpow (by positivity) hc (show 0 ≤ 2 * a by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
    show a⁻¹ * (2 * a) = 2 by field_simp, Real.rpow_two] at hr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy (2 * a))
  rw [mul_one, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hf T hT) (sq_nonneg t)).trans hr

/-- Summing the tail at dyadic thresholds. -/
private lemma dyadic {L : ι → ℝ} (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1)
    (tail : ∀ t : ℝ, 0 < t → ∀ T ⊆ Y, (∀ i ∈ T, t ≤ L i) → t ^ 2 * ∑ i ∈ T, ν i ≤ 1) (k : ℕ) :
    ∑ i ∈ Y, ν i * min (L i) (2 ^ k) ≤ 3 - 2 / (2 ^ k : ℝ) := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, div_one, show (3 : ℝ) - 2 = 1 by norm_num]
    refine le_trans (b := ∑ i ∈ Y, ν i) ?_ hw.le
    exact sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hn i) (min_le_right ..)
  | succ k ih =>
    let t := (2 : ℝ) ^ k
    have ht : 0 < t := by unfold t; positivity
    let T := Y.filter fun i ↦ t ≤ L i
    have hs := tail t ht T (filter_subset _ _) fun i hi ↦ (mem_filter.mp hi).2
    have h' : (∑ i ∈ T, ν i) * t ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      linarith only [hs]
    calc
      _ ≤ (∑ i ∈ Y, ν i * min (L i) t) + (∑ i ∈ T, ν i) * t := by
        rw [pow_succ, sum_mul, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        change ν i * min (L i) (t * 2) ≤ _
        split
        next h =>
          rw [min_eq_right h]
          linarith only [mul_le_mul_of_nonneg_left (min_le_right (L i) (t * 2)) (hn i)]
        next h =>
          rw [min_eq_left (le_of_not_ge h), add_zero]
          exact mul_le_mul_of_nonneg_left (min_le_left ..) (hn i)
      _ ≤ (3 - 2 / t) + 1 / t := add_le_add ih h'
      _ = _ := by rw [pow_succ]; unfold t; ring

theorem Spread.moment (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) :
    ∑ i ∈ Y, ν i * ((Y.card : ℝ) * ν i) ^ a ≤ 3 := by
  have ht := dyadic hn hw (L := fun i ↦ ((Y.card : ℝ) * ν i) ^ a)
    (fun _ hp _ hT ↦ hf.tail hn hw ha hp hT) Y.card
  have hy : 1 ≤ (Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
  refine le_trans (le_of_eq ?_) (ht.trans (sub_le_self _ (by positivity)))
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : ν i ≤ 1 := (single_le_sum (f := ν) (fun j _ ↦ hn j) hi).trans_eq hw
  have h := (Real.rpow_le_rpow (mul_nonneg (by positivity) (hn i))
    (mul_le_of_le_one_right (show 0 ≤ (Y.card : ℝ) by positivity) hi') ha.le).trans
    (Real.rpow_le_self_of_one_le hy ha')
  rw [min_eq_left (h.trans (by exact_mod_cast (show Y.card < 2 ^ Y.card from Nat.lt_two_pow_self).le))]

theorem inv_moment (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) :
    ∑ i ∈ Y, ν i * ((Y.card : ℝ) * ν i) ^ (-a) ≤ 2 := by
  have hy : 0 < (Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ Y, ((Y.card : ℝ) * ν i + 1) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      generalize hu : (Y.card : ℝ) * ν i = x
      have hx : 0 ≤ x := hu ▸ mul_nonneg hy.le (hn i)
      rcases hx.eq_or_lt with rfl | hx
      · simp
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx, ← sub_eq_add_neg]
      rcases le_total 1 x with h | h
      · exact le_add_of_le_of_nonneg (Real.rpow_le_self_of_one_le h (by linarith)) zero_le_one
      exact le_add_of_nonneg_of_le hx.le (Real.rpow_le_one hx.le h (by linarith))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hw]; simp; ring

private lemma gap_sq {x : ℝ} (hx : 1 ≤ x) (hs : 0 < s) (ha : 2 * s ≤ a) :
    (x ^ s - 1) ^ 2 ≤ (2 * s / a) ^ 2 * x ^ a := by
  have ha' : 0 < a := by linarith
  have hv := one_le_rpow hx (show 0 ≤ a / 2 by positivity)
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x ^ (a / 2) - 1 by linarith)
    (show 0 ≤ 2 * s / a by positivity) ((div_le_one ha').mpr ha)
  have hn : 0 ≤ x := by linarith
  rw [show 1 + (x ^ (a / 2) - 1) = x ^ (a / 2) by ring, ← Real.rpow_mul hn,
    show a / 2 * (2 * s / a) = s by field_simp] at he
  have h : x ^ s - 1 ≤ 2 * s / a * x ^ (a / 2) := by
    linarith [show 0 < 2 * s / a by positivity]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (one_le_rpow hx hs.le)) h 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hn, show a / 2 * ↑(2 : ℕ) = a by push_cast; ring]

private lemma gap_pos {z : ℝ} (hz : 1 ≤ z) :
    2 * z⁻¹ + z ^ 2 - 3 ≤ 3 * (z - 1) ^ 2 ∧
    2 * z + z⁻¹ ^ 2 - 3 ≤ 3 * (z - 1) ^ 2 := by
  have hp : 0 < z := by linarith
  constructor
  · field_simp
    linarith only [mul_nonneg (sq_nonneg (z - 1)) (sub_nonneg.mpr hz)]
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (z - 1)) (sub_nonneg.mpr hz))
    (show 0 ≤ 3 * z + 1 by positivity)]

private lemma gap {x : ℝ} (hx : 0 < x) (hs : 0 < s) (ha : 2 * s ≤ a) :
    2 * x ^ (-s) + (x ^ s) ^ 2 - 3 ≤
      3 * (2 * s / a) ^ 2 * (x ^ a + x ^ (-a)) := by
  rcases le_total 1 x with h | h
  · rw [Real.rpow_neg hx.le]
    refine (gap_pos (one_le_rpow h hs.le)).1.trans ?_
    linarith only [gap_sq h hs ha, mul_nonneg (sq_nonneg (2 * s / a))
      (Real.rpow_nonneg hx.le (-a))]
  have hi := one_le_inv₀ hx |>.mpr h
  have hh := (gap_pos (one_le_rpow hi hs.le)).2
  have hh' := gap_sq hi hs ha
  rw [Real.inv_rpow hx.le, inv_inv] at hh
  simp only [Real.inv_rpow hx.le] at hh'
  rw [Real.rpow_neg hx.le, Real.rpow_neg hx.le]
  linarith only [hh, hh', mul_nonneg (sq_nonneg (2 * s / a)) (Real.rpow_nonneg hx.le a)]

private lemma Spread.balance (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hs' : 2 * s ≤ a) :
    2 * (∑ i ∈ Y, ν i * ((Y.card : ℝ) * ν i) ^ (-s)) +
      (∑ i ∈ Y, ν i * (((Y.card : ℝ) * ν i) ^ s) ^ 2) - 3 ≤ 15 * (2 * s / a) ^ 2 := by
  have h1 := hf.moment hn hw ha ha'
  have h2 := inv_moment hn hw ha ha'
  let x i := (Y.card : ℝ) * ν i
  have h : ∑ i ∈ Y, ν i * (2 * (x i) ^ (-s) + ((x i) ^ s) ^ 2 - 3) ≤
      ∑ i ∈ Y, ν i * (3 * (2 * s / a) ^ 2 * ((x i) ^ a + (x i) ^ (-a))) := by
    refine sum_le_sum fun i hi ↦ ?_
    rcases (hn i).eq_or_lt with hz | hp
    · simp [← hz]
    have hy : 0 < (Y.card : ℝ) := by
      exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
    exact mul_le_mul_of_nonneg_left (gap (mul_pos hy hp) hs hs') hp.le
  simp only [x, mul_sub, mul_add, mul_left_comm (ν _) 2, mul_left_comm (ν _) (3 * _),
    sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hw, one_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (2 * s / a))]

/-- The factor taking the normalized powered weights back to the original ones. -/
def correct (ν : ι → ℝ) (Y : Finset ι) (h : ℝ) (i : ι) :=
  (∑ j ∈ Y, ν j ^ h) * ν i ^ (1 - h)

theorem correct_nn (hn : ∀ i, 0 ≤ ν i) (Y : Finset ι) (h : ℝ) (i : ι) :
    0 ≤ correct ν Y h i :=
  mul_nonneg (sum_nonneg fun j _ ↦ Real.rpow_nonneg (hn j) _) (Real.rpow_nonneg (hn i) _)

theorem correct_mul (hn : ∀ i, 0 ≤ ν i) (Y : Finset ι) {h : ℝ} (hh : 0 < h) (i : ι) :
    ν i ^ h * correct ν Y h i = (∑ j ∈ Y, ν j ^ h) * ν i := by
  rw [correct, mul_left_comm]
  congr 1
  rcases (hn i).eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hh.ne', zero_mul]
  rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]

private lemma correct_eq (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1)
    (hs : s < 1) (i : ι) :
    correct ν Y (1 - s) i =
      (∑ j ∈ Y, ν j * ((Y.card : ℝ) * ν j) ^ (-s)) * ((Y.card : ℝ) * ν i) ^ s := by
  have hy : 0 < (Y.card : ℝ) := by
    obtain ⟨j, hj, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨j, hj⟩)
  rw [correct, sub_sub_cancel, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.mul_rpow hy.le (hn j), Real.mul_rpow hy.le (hn i), Real.rpow_neg hy.le]
  rcases (hn j).eq_or_lt with hz | hp
  · simp [← hz, Real.zero_rpow (sub_pos.mpr hs).ne']
  rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_neg hp.le]
  have h₁ := Real.rpow_pos_of_pos hy s
  have h₂ := Real.rpow_pos_of_pos hp s
  field_simp


theorem correct_mean (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1)
    {h : ℝ} (hh : 0 < h) : 1 ≤ ∑ i ∈ Y, ν i * correct ν Y h i := by
  let Z := ∑ i ∈ Y, ν i ^ h
  have hp : 0 < Z := by
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact sum_pos' (fun j _ ↦ Real.rpow_nonneg (hn j) _) ⟨i, hi,
      Real.rpow_pos_of_pos ((hn i).lt_of_ne (Ne.symm hne)) _⟩
  apply le_of_mul_le_mul_left _ hp
  have h : ∑ i ∈ Y, (2 * (Z * ν i) - ν i ^ h) ≤ ∑ i ∈ Y, Z * (ν i * correct ν Y h i) := by
    refine sum_le_sum fun i _ ↦ ?_
    have he : ν i ^ h * correct ν Y h i = Z * ν i := correct_mul hn Y hh i
    have hs := mul_nonneg (Real.rpow_nonneg (hn i) h) (sq_nonneg (correct ν Y h i - 1))
    rw [← mul_assoc Z, ← he]
    linarith only [hs]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hw, mul_one] at h
  unfold Z at *
  linarith only [h]

private lemma Spread.correct_sq (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hs' : 2 * s ≤ a) :
    ∑ i ∈ Y, ν i * correct ν Y (1 - s) i ^ 2 ≤ exp (15 * (2 * s / a) ^ 2) := by
  let A := ∑ j ∈ Y, ν j * ((Y.card : ℝ) * ν j) ^ (-s)
  let B := ∑ j ∈ Y, ν j * (((Y.card : ℝ) * ν j) ^ s) ^ 2
  have hA : 0 ≤ A := sum_nonneg fun j _ ↦ mul_nonneg (hn j)
    (Real.rpow_nonneg (mul_nonneg (by positivity) (hn j)) _)
  have hB : 0 ≤ B := sum_nonneg fun j _ ↦ mul_nonneg (hn j) (sq_nonneg _)
  have ht (x : ℝ) : x ≤ exp (x - 1) := by linarith only [add_one_le_exp (x - 1)]
  have he : (∑ i ∈ Y, ν i * correct ν Y (1 - s) i ^ 2) = A ^ 2 * B := by
    unfold B
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [correct_eq hn hw (by linarith), mul_pow, mul_left_comm]
  rw [he]
  refine (mul_le_mul (pow_le_pow_left₀ hA (ht A) 2) (ht B) hB (by positivity)).trans ?_
  rw [sq, ← exp_add, ← exp_add, exp_le_exp]
  have hb : 2 * A + B - 3 ≤ 15 * (2 * s / a) ^ 2 := hf.balance hn hw ha ha' hs hs'
  linarith

/-- This test costs only a quadratic error before taking the large row power. -/
theorem Spread.correct_test (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hs' : 2 * s ≤ a) :
    ∑ i ∈ Y, ν i * correct ν Y (1 - s) i ^ (1 - s)⁻¹ ≤
      exp (15 * (2 * s / a) ^ 2) := by
  let p := (1 - s)⁻¹ / 2
  have hh : 0 < 1 - s := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by unfold p; rw [inv_eq_one_div]; field_simp; linarith
  let E := exp (15 * (2 * s / a) ^ 2)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hs2 := hf.correct_sq hn hw ha ha' hs hs'
  calc
    _ ≤ ∑ i ∈ Y, ν i * (1 + p * (correct ν Y (1 - s) i ^ 2 - 1)) := by
      refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hn i)
      let x := correct ν Y (1 - s) i
      have hx : 0 ≤ x := correct_nn hn _ _ _
      have hu := rpow_one_add_le_one_add_mul_self
        (show -1 ≤ x ^ 2 - 1 by linarith [sq_nonneg x]) hp hp'
      rw [show 1 + (x ^ 2 - 1) = x ^ 2 by ring, ← Real.rpow_natCast_mul hx,
        show ↑(2 : ℕ) * p = (1 - s)⁻¹ by unfold p; push_cast; ring] at hu
      exact hu
    _ ≤ _ := by
      simp only [mul_add, mul_one, mul_left_comm (ν _) p, mul_sub, sum_add_distrib, ← mul_sum,
        sum_sub_distrib, ← sum_mul, hw]
      change _ ≤ E
      change _ ≤ E at hs2
      linarith only [mul_le_mul_of_nonneg_left hs2 hp, mul_nonneg (sub_nonneg.mpr hp')
        (sub_nonneg.mpr he)]

end DiagonalRamseyImpl.Push
