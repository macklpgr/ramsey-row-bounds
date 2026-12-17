/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushEnclosure

/-!
# The finite-power response of a row

The compact comparison is uniform for large powers. Outside the box one
of the four perturbations dominates a bound of degree eighteen.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


/-- Multiplicative change in a row's contribution after tilting one column measure. -/
def response (H : ℕ) (x : ℝ) : ℝ := max (1 + x / H) 0 ^ H

theorem response_nn (H : ℕ) (x : ℝ) : 0 ≤ response H x :=
  pow_nonneg (le_max_right ..) _

@[simp] theorem response_zero (H : ℕ) : response H 0 = 1 := by
  simp [response]

theorem response_mono (H : ℕ) : Monotone (response H) := by
  intro x y h
  unfold response
  gcongr

theorem response_tangent {H : ℕ} (h : 0 < (H : ℝ)) (x : ℝ) :
    1 + x ≤ response H x := by
  let t := max (1 + x / H) 0
  have ht : 0 ≤ t := le_max_right _ _
  have hn : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by exact_mod_cast h)
  calc
    _ = 1 + (H : ℝ) * ((1 + x / H) - 1) := by field_simp; ring
    _ ≤ 1 + (H : ℝ) * (t - 1) := by gcongr; exact le_max_left ..
    _ ≤ (1 + (t - 1)) ^ (H : ℝ) :=
      one_add_mul_self_le_rpow_one_add (by linarith) hn
    _ = _ := by rw [Real.rpow_natCast, add_sub_cancel]; rfl

theorem response_sq {H : ℕ} (h : 2 ≤ (H : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 2) ^ 2 ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  calc
    _ = (1 + ((H : ℝ) / 2) * (x / H)) ^ 2 := by field_simp
    _ ≤ ((1 + x / H) ^ ((H : ℝ) / 2)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (one_add_mul_self_le_rpow_one_add (by linarith [div_nonneg hx hp.le]) (by linarith)) _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 2 * ↑(2 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      simp only [response, max_eq_left (show 0 ≤ 1 + x / H by positivity)]

private lemma response_compact {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x : ℝ} (hx : |x| ≤ 1025) : 0.999999 * exp x ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  have hx' : 0 < (H : ℝ) + x := by linarith
  have hb : exp (x / (H + x)) ≤ 1 + x / H := by
    rw [← inv_inv (exp _), ← exp_neg]
    have hi : 0 < 1 + x / H := by rw [← div_self hp.ne', ← add_div]; positivity
    rw [inv_le_comm₀ (exp_pos _) hi]
    refine le_trans ?_ (add_one_le_exp _)
    rw [← div_self hp.ne', ← add_div, inv_div]
    exact le_of_eq (by field_simp; ring)
  calc
    _ ≤ exp (-0.000001) * exp x := by
      gcongr
      linarith only [add_one_le_exp (-0.000001)]
    _ ≤ exp ((H : ℝ) * (x / (H + x))) := by
      rw [← exp_add, exp_le_exp, ← mul_div_assoc, le_div_iff₀ hx']
      nlinarith
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (hb.trans (le_max_left ..)) _

private lemma response_large {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {m : ℝ} (hm : 1024 ≤ m) : 1e13 * m ^ 18 ≤ response H (0.18 * m) := by
  have hp : (0 : ℝ) < H := by linarith
  have hq : 0 < (H : ℝ) + 184.32 := by positivity
  let t := (0.18 * m - 184.32) / (H + 184.32)
  have ht : 0 ≤ t := div_nonneg (by linarith) hq.le
  have hr : m / 1024 ≤ (1 + t) ^ ((H : ℝ) / 18) := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) (by linarith))
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  have hc : 1e13 * (1024 : ℝ) ^ 18 ≤ response H 184.32 := by
    have hc := Cert.plus_sound (n := 10 ^ 74) (d := 1) (x := 18432000000000)
      (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hc
    refine le_trans ?_ (response_compact h (by norm_num))
    norm_num
    linarith
  have hm' : 0 ≤ m := by linarith
  calc
    _ = (1e13 * (1024 : ℝ) ^ 18) * (m / 1024) ^ 18 := by ring
    _ ≤ response H 184.32 * ((1 + t) ^ ((H : ℝ) / 18)) ^ 18 :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (response_nn ..)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 18 * ↑(18 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      unfold response
      rw [max_eq_left (by positivity), max_eq_left (by positivity), ← mul_pow]
      congr 1
      unfold t
      field_simp
      ring

private lemma response_main {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {m : ℝ} (hm : 1024 ≤ m) : 1e2 * m ^ 18 ≤ response H (0.129 * m) := by
  have hp : (0 : ℝ) < H := by linarith
  have hq : 0 < (H : ℝ) + 132.096 := by positivity
  let t := (0.129 * m - 132.096) / (H + 132.096)
  have ht : 0 ≤ t := div_nonneg (by linarith) hq.le
  have hr : m / 1024 ≤ (1 + t) ^ ((H : ℝ) / 18) := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) (by linarith))
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  have hc : 1e2 * (1024 : ℝ) ^ 18 ≤ response H 132.096 := by
    have hc := Cert.plus_sound (n := 10 ^ 57) (d := 1) (x := 13209600000000)
      (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hc
    refine le_trans ?_ (response_compact h (by norm_num))
    norm_num
    linarith
  have hm' : 0 ≤ m := by linarith
  calc
    _ = (1e2 * (1024 : ℝ) ^ 18) * (m / 1024) ^ 18 := by ring
    _ ≤ response H 132.096 * ((1 + t) ^ ((H : ℝ) / 18)) ^ 18 :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (response_nn ..)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 18 * ↑(18 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      unfold response
      rw [max_eq_left (by positivity), max_eq_left (by positivity), ← mul_pow]
      congr 1
      unfold t
      field_simp
      ring

private lemma poly_tail {P : Profile} (hp : P.Valid) {x y m : ℝ} (hm : 1024 ≤ m)
    (hx : |x| ≤ m) (hy : |y| ≤ m) :
    P.C + P.poly x y ≤ 8 * m ^ 18 := by
  have hc : 0 ≤ m := by linarith
  have hs : |x + y| ≤ 2 * m := by linarith only [hx, hy, abs_add_le x y]
  have hw : |1 + (P.w : ℝ) * (x + y)| ≤ m := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hp.wlo]
    linarith only [mul_le_mul hp.whi hs (abs_nonneg _) (by norm_num), hm]
  have hf : |P.factor (x + y)| ≤ 2 * m ^ 16 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hp.blo, abs_pow, abs_of_nonneg hp.dlo, two_mul]
    exact add_le_add ((mul_le_of_le_one_left (by positivity) hp.bhi).trans
      (pow_le_pow_left₀ (abs_nonneg _) hw _)) (hp.dhi.trans (one_le_pow₀ (by linarith)))
  have linear {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : |t| ≤ m) : a * t ≤ m :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) ha).trans
      (mul_le_of_le_one_left hc ha')
  have hk : P.factor (x + y) * (x * y) ≤ 2 * m ^ 18 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, show 2 * m ^ 18 = 2 * m ^ 16 * (m * m) by ring]
    exact mul_le_mul hf (mul_le_mul hx hy (abs_nonneg _) hc) (by positivity) (by positivity)
  have hpow : m ≤ m ^ 18 := le_self_pow₀ (by linarith) (by decide)
  have hpow₂ : m^2 ≤ m ^ 18 := pow_le_pow_right₀ (by linarith) (by decide)
  have hxy : P.T * (x^2-y^2) ≤ 2*m^2 := by
    have hxl := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hyl := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hxl hyl
    linarith only [hxl, hyl,mul_le_mul_of_nonneg_right hp.thi (sq_nonneg x),
      mul_le_mul_of_nonneg_right hp.tlo (sq_nonneg y)]
  unfold Profile.poly Profile.basePoly
  linarith only [hp.chi, hm, linear hp.alo hp.ahi hx, linear hp.alo' hp.ahi' hy, hk, hpow, hpow₂, hxy, sq_nonneg (x-y)]

/-- Product of the responses from the two sets of columns. -/
def both (H : ℕ) (x y : ℝ) := response H x * response H y

theorem both_nn (H : ℕ) (x y : ℝ) : 0 ≤ both H x y :=
  mul_nonneg (response_nn ..) (response_nn ..)

private lemma both_large {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x y m : ℝ} (hm : 1024 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm' : 0.18 * m ≤ max x y) : 1e13 * m ^ 18 ≤ both H x y := by
  refine (response_large h hm).trans ?_
  rcases le_max_iff.mp hm' with hl | hr
  · have hs : 1 ≤ response H y := by simpa using response_mono H hy
    exact (response_mono H hl).trans (le_mul_of_one_le_right (response_nn ..) hs)
  have hs : 1 ≤ response H x := by simpa using response_mono H hx
  exact (response_mono H hr).trans (le_mul_of_one_le_left (response_nn ..) hs)

private lemma both_main {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x y m : ℝ} (hm : 1024 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm' : 0.129 * m ≤ max x y) : 1e2 * m ^ 18 ≤ both H x y := by
  refine (response_main h hm).trans ?_
  rcases le_max_iff.mp hm' with hl | hr
  · have hs : 1 ≤ response H y := by simpa using response_mono H hy
    exact (response_mono H hl).trans (le_mul_of_one_le_right (response_nn ..) hs)
  have hs : 1 ≤ response H x := by simpa using response_mono H hx
  exact (response_mono H hr).trans (le_mul_of_one_le_left (response_nn ..) hs)

private lemma response_tail {P : Profile} (hp : P.Valid) {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x y t u : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|)
    (hm : 1024 ≤ max |x| |y|) :
    P.C + P.poly x y ≤ combine P.z P.r (both H) t u := by
  let m := max |x| |y|
  refine (poly_tail hp hm (le_max_left ..) (le_max_right ..)).trans ?_
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0.18 * |x| ≤ a)
      (hb' : 0.18 * |y| ≤ b) : 1e13 * m ^ 18 ≤ both H a b := by
    apply both_large h hm ha hb
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.18)]
    exact max_le_max ha' hb'
  have ht : 0.18 * |x| ≤ 0.19 * |t| := by
    linarith only [abs_abs_sub_abs_le_abs_sub t x, neg_le_abs (|t| - |x|), hx, abs_nonneg x]
  have hu : 0.18 * |y| ≤ 0.19 * |u| := by
    linarith only [abs_abs_sub_abs_le_abs_sub u y, neg_le_abs (|u| - |y|), hy, abs_nonneg y]
  unfold combine
  have h₀ := both_nn H t (P.z * u)
  have he := le_mul_of_one_le_left h₀ hp.rlo
  have h₁ := both_nn H t (-0.19 * u)
  have h₂ := both_nn H (-0.19 * t) u
  have h₃ := both_nn H (-0.19 * t) (-0.19 * u)
  rcases le_total 0 t with ht' | ht' <;> rcases le_total 0 u with hu' | hu'
  · rw [abs_of_nonneg ht'] at ht
    rw [abs_of_nonneg hu'] at hu
    have hzu : 0.129 * |y| ≤ P.z * u := by
      have hv := mul_le_mul_of_nonneg_right hp.zlo hu'
      linarith only [hv, abs_abs_sub_abs_le_abs_sub u y, neg_le_abs (|u| - |y|), hy,
        abs_nonneg y, abs_of_nonneg hu']
    have z : 1e2 * m ^ 18 ≤ both H t (P.z * u) := by
      refine both_main h hm ht' (by linarith [abs_nonneg y]) ?_
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.129)]
      exact max_le_max (by linarith [abs_nonneg x]) hzu
    linarith only [z, h₀, h₁, h₂, h₃, he]
  · rw [abs_of_nonneg ht'] at ht
    rw [abs_of_nonpos hu'] at hu
    have z := step ht' (b := -0.19 * u) (by linarith) (by linarith) (by linarith)
    linarith only [z, h₀, h₁, h₂, h₃, he]
  · rw [abs_of_nonpos ht'] at ht
    rw [abs_of_nonneg hu'] at hu
    have z := step (a := -0.19 * t) (by linarith) hu' (by linarith) (by linarith)
    linarith only [z, h₀, h₁, h₂, h₃, he]
  rw [abs_of_nonpos ht'] at ht
  rw [abs_of_nonpos hu'] at hu
  have z := step (a := -0.19 * t) (b := -0.19 * u) (by linarith) (by linarith)
    (by linarith) (by linarith)
  linarith only [z, h₀, h₁, h₂, h₃, he]

private lemma compact_near {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x t : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hu : |x| ≤ 1024) {a : ℝ} (ha : |a| ≤ 1) :
    0.999996 * exp (a * x) ≤ response H (a * t) := by
  have ht : |t| ≤ 1025 := by linarith only [hx, hu, abs_sub_abs_le_abs_sub t x]
  have he : |a * t| ≤ 1025 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ht
  have hg : |a * t - a * x| ≤ 0.000002 := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ?_
    linarith
  refine le_trans ?_ (response_compact h he)
  calc
    _ ≤ 0.999999 * (exp (-0.000002) * exp (a * x)) := by
      linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-0.000002)) (exp_pos (a * x)).le,
        exp_pos (a * x)]
    _ ≤ _ := by
      rw [← exp_add]
      gcongr
      linarith only [(abs_le.mp hg).1]

/-- Comparison on the whole plane. The polynomial uses the common
reference scales and the response uses the true scales in each row. -/
theorem response_bound {P : Profile} (hp : P.Valid) {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x y t u : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|) :
    P.C + P.poly x y ≤ combine P.z P.r (both H) t u := by
  rcases le_total 1024 (max |x| |y|) with hm | hm
  · exact response_tail hp h hx hy hm
  obtain ⟨hl, hr⟩ := max_le_iff.mp hm
  refine (hp.compact hl hr).trans ?_
  have hh {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      0.99999 * exp (a * x + b * y) ≤ both H (a * t) (b * u) := by
    rw [exp_add]
    refine le_trans ?_ (mul_le_mul (compact_near h hx hl ha) (compact_near h hy hr hb)
      (by positivity) (response_nn ..))
    linarith only [mul_nonneg (exp_pos (a * x)).le (exp_pos (b * y)).le]
  have hz : |(P.z : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hp.zlo], hp.zhi.le⟩
  have h₁ := hh (a := 1) (by norm_num) hz
  have h₂ := both_nn H t (-0.19 * u)
  have h₃ := both_nn H (-0.19 * t) u
  have h₄ := hh (a := -0.19) (b := -0.19) (by norm_num) (by norm_num)
  simp only [one_mul] at h₁
  unfold envelope combine
  rw [mul_add (-0.19 : ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp.rlo), h₂, h₃, h₄]

end DiagonalRamseyImpl.Push
