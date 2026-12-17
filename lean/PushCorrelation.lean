/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushLayer
public import PushAverage

/-!
# Column tilts as scaled Gram kernels

The pivot tilt is centered in the powered measure. Its effect on another
row is a symmetric Gram entry times a factor depending only on that row.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology

namespace Layer

variable {ι : Type} {h : ℝ} {μ : ι → ℝ} {X : Finset ι} {H : ℕ}

variable (A : Layer ι h)

def total := ∑ j ∈ A.Y, A.ν j ^ h

/-- The probability of adjacency in the powered and ordinary measures. -/
def mass (i : ι) := (∑ j ∈ A.Y, A.ν j ^ h * link A.G i j) / A.total
def prob (i : ι) := ∑ j ∈ A.Y, A.ν j * link A.G i j

def factor (i : ι) := A.total * A.mass i / A.base i

def diff (H : ℕ) (i : ι) := H * (A.prob i - A.mass i) / A.mass i

def centered (i j : ι) := link A.G i j / A.mass i - 1

def tilt (v : ι) (u : ℝ) (j : ι) := 1 + u * A.centered v j

def gram (H : ℕ) (v i : ι) :=
  ∑ j ∈ A.Y, ((H : ℝ) * A.ν j ^ h / A.total) * A.centered v j * A.centered i j

def corr (H : ℕ) (v i : ι) := A.gram H v i * A.factor i

theorem kernel (hn : ∀ j, 0 ≤ A.ν j) (H : ℕ) (S : Finset ι) :
    Kernel S (A.gram H) := by
  have ht : 0 ≤ A.total := sum_nonneg fun j _ ↦ Real.rpow_nonneg (hn j) _
  exact kernel_of_gram A.Y (ν := fun j ↦ (H : ℝ) * A.ν j ^ h / A.total)
    (fun j ↦ div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hn j) h)) ht) A.centered

theorem total_pos (hn : ∀ j, 0 ≤ A.ν j) (hw : ∑ j ∈ A.Y, A.ν j = 1) : 0 < A.total := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
    rw [hw]; norm_num)
  exact sum_pos' (fun j _ ↦ Real.rpow_nonneg (hn j) _) ⟨i, hi,
    Real.rpow_pos_of_pos ((hn i).lt_of_ne (Ne.symm hne)) _⟩

theorem base_eq (ht : 0 < A.total) (i : ι) :
    A.base i = A.total * (A.mass i - A.d) := by
  rw [mass, mul_sub, mul_div_cancel₀ _ ht.ne']
  simp [base, raw, mul_sub, sum_sub_distrib, ← sum_mul, total]

theorem mass_gt (ht : 0 < A.total) {i : ι} (hi : 0 < A.base i) :
    A.d < A.mass i := by
  rw [A.base_eq ht i] at hi
  exact sub_pos.mp (pos_of_mul_pos_right hi ht.le)

theorem mass_le (hn : ∀ j, 0 ≤ A.ν j) (ht : 0 < A.total) (i : ι) :
    A.mass i ≤ 1 := by
  rw [mass, div_le_one ht]
  exact sum_le_sum fun j _ ↦ mul_le_of_le_one_right
    (Real.rpow_nonneg (hn j) _) (link_le ..)

theorem factor_ge (ht : 0 < A.total) (hd : 0 ≤ A.d) {i : ι} (hi : 0 < A.base i) :
    1 ≤ A.factor i := by
  rw [factor, le_div_iff₀ hi, one_mul, A.base_eq ht]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hd) ht.le

private lemma centered_zero {v : ι} (ht : 0 < A.total) (hv : 0 < A.mass v) :
    ∑ j ∈ A.Y, A.ν j ^ h * A.centered v j = 0 := by
  simp only [centered, mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div]
  rw [sub_eq_zero, div_eq_iff hv.ne']
  change _ = A.total * A.mass v
  rw [mass, mul_div_cancel₀ _ ht.ne']

theorem ratio_tilt (ht : 0 < A.total) (hH : 0 < (H : ℝ)) {v i : ι}
    (hv : 0 < A.mass v) (hi : 0 < A.mass i) (ha : 0 < A.base i) (u : ℝ) :
    A.ratio i (A.tilt v u) = 1 + u * A.corr H v i / H := by
  have h₀ := A.centered_zero ht hv
  have hr : (H : ℝ) * (A.raw i (A.tilt v u) - A.base i) =
      u * A.gram H v i * (A.total * A.mass i) := by
    have hc : u * A.gram H v i * (A.total * A.mass i) =
        u * A.gram H v i * (A.total * A.mass i) +
        ((H : ℝ) * u * (A.mass i - A.d)) * ∑ j ∈ A.Y, A.ν j ^ h * A.centered v j := by
      rw [h₀]; ring
    rw [hc]
    simp only [base, raw, tilt, gram, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib,
      Pi.one_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show A.centered i j = link A.G i j / A.mass i - 1 by rfl]
    field_simp
    ring
  rw [ratio, corr, factor]
  field_simp
  linarith only [hr]

theorem gain_tilt (ht : 0 < A.total) (hH : 0 < (H : ℝ)) {v i : ι}
    (hv : 0 < A.mass v) (hi : 0 < A.mass i) (ha : 0 < A.base i) (u : ℝ) :
    A.gain H i (A.tilt v u) = response H (u * A.corr H v i) := by
  rw [gain, A.ratio_tilt ht hH hv hi ha, response]

theorem ratio_correct (ht : 0 < A.total) (hn : ∀ j, 0 ≤ A.ν j) (hw : ∑ j ∈ A.Y, A.ν j = 1)
    (hh : 0 < h) (hH : 0 < (H : ℝ)) {i : ι} (hi : 0 < A.mass i) (ha : 0 < A.base i) :
    A.ratio i (correct A.ν A.Y h) = 1 + A.factor i * A.diff H i / H := by
  have he : A.raw i (correct A.ν A.Y h) = A.total * (A.prob i - A.d) := by
    calc
      _ = ∑ j ∈ A.Y, A.total * (A.ν j * link A.G i j - A.ν j * A.d) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_right_comm, correct_mul hn A.Y hh]
        unfold total; ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, hw, one_mul, prob]
  rw [ratio, he, factor, diff]
  field_simp
  linarith only [A.base_eq ht i]

variable {A}

theorem Maximal.total (o : A.Maximal H X μ) : 0 < A.total := A.total_pos o.nonneg o.unit

theorem Maximal.high (o : A.Maximal H X μ) (hd : 0 ≤ A.d)
    {i : ι} (hi : i ∈ X) (hp : 0 < μ i) : 0 < A.mass i :=
  hd.trans_lt (A.mass_gt o.total (o.active i hi hp))

theorem Maximal.mean (o : A.Maximal H X μ) {t f : ι → ℝ}
    (ht : ∀ i ∈ X, 0 < μ i → A.ratio i f = 1 + t i / H) :
    ∑ i ∈ X, μ i * t i = (H : ℝ) * (∑ j ∈ A.Y, A.ν j * f j - 1) := by
  have hh : 0 < (H : ℝ) := by exact_mod_cast o.pow_pos
  rw [← o.marginal, ← o.row_unit, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  rw [ht i hi hp]
  field_simp
  ring

theorem Maximal.center (o : A.Maximal H X μ) (hd : 0 ≤ A.d) (hh : 2 ≤ (H : ℝ))
    (hc : A.cost (correct A.ν A.Y h) ^ H ≤ 1 + 1e-36) :
    ∑ i ∈ X, μ i * |A.diff H i| ≤ 4e-18 := by
  let t (i : ι) := A.factor i * A.diff H i
  have hp : (0 : ℝ) < H := by linarith
  have he (i : ι) (hi : i ∈ X) (hu : 0 < μ i) :
      A.ratio i (correct A.ν A.Y h) = 1 + t i / H :=
    A.ratio_correct o.total o.nonneg o.unit o.exponent hp (o.high hd hi hu) (o.active i hi hu)
  have ht : 0 ≤ ∑ i ∈ X, μ i * t i := by
    rw [o.mean he]
    exact mul_nonneg hp.le (sub_nonneg.mpr (correct_mean o.nonneg o.unit o.exponent))
  have hr : ∑ i ∈ X, μ i * response H (t i) ≤ 1 + 1e-36 := by
    refine le_trans (le_of_eq ?_) ((o.free _ (correct_nn o.nonneg A.Y h)).trans hc)
    refine sum_congr rfl fun i hi ↦ ?_
    rcases (o.row_nn i).eq_or_lt with hz | hu
    · simp [← hz]
    rw [gain, he i hi hu, response]
  refine le_trans ?_ (center_small hh o.row_nn o.row_unit ht hr)
  refine sum_le_sum fun i hi ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hu
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [show t i = A.factor i * A.diff H i by rfl, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) ((A.factor_ge o.total hd (o.active i hi hu)).trans
    (le_abs_self _))

end Layer

end DiagonalRamseyImpl.Push
