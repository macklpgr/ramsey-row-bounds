module

public import DiagonalRamseyImpl.Powers

/-!
# Certifying the red and blue restrictions

On the blue restriction, reweight columns according to whether the pivot sends
a red edge to them. The cost of this test has a relative entropy as its first
derivative. Two power tangents then give an affine majorant on the whole
interval of possible blue masses. Only its two endpoints need checking.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Filter Topology

/-- Multiplier on the red columns of total mass `m`. -/
def boost (m z : ℝ) := 1 - z + z / m

/-- Total mass of the changed column weights. -/
def tilt (m z h : ℝ) := m * boost m z ^ h⁻¹ + (1 - m) * (1 - z) ^ h⁻¹

/-- Relative entropy of the changed two-point distribution. -/
def charge (p z : ℝ) :=
  p * boost p z * log (boost p z) + (1 - p) * (1 - z) * log (1 - z)

theorem boost_pos {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z < 1) :
    0 < boost p z := add_pos_of_pos_of_nonneg (by linarith) (div_nonneg hz hp.le)

theorem boost_id {p : ℝ} (hp : 0 < p) (z : ℝ) :
    p * boost p z + (1 - p) * (1 - z) = 1 := by
  unfold boost
  field_simp
  ring

theorem tilt_ge {p z h : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hz : 0 ≤ z) (hz' : z < 1)
    (hh : 0 < h) (hh' : h ≤ 1) : 1 ≤ tilt p z h := by
  have t := (convexOn_rpow ((one_le_inv₀ hh).mpr hh')).2
    (Set.mem_Ici.mpr (boost_pos hp hz hz').le) (Set.mem_Ici.mpr (sub_nonneg.mpr hz'.le))
    hp.le (sub_nonneg.mpr hp') (by ring)
  simpa only [smul_eq_mul, boost_id hp, Real.one_rpow, tilt] using t

/-- Increasing the mass of the red columns decreases the cost of the tilt. -/
theorem tilt_le {p m z h : ℝ} (hp : 0 < p) (hm : p ≤ m) (hz : 0 ≤ z) (hz' : z < 1)
    (hh : 0 < h) (hh' : h ≤ 1) : tilt m z h ≤ tilt p z h := by
  have hm0 : 0 < m := hp.trans_le hm
  have hpm := (div_le_one hm0).mpr hm
  have t := (convexOn_rpow ((one_le_inv₀ hh).mpr hh')).2
    (Set.mem_Ici.mpr (boost_pos hp hz hz').le) (Set.mem_Ici.mpr (sub_nonneg.mpr hz'.le))
    (div_nonneg hp.le hm0.le) (sub_nonneg.mpr hpm) (by ring)
  have he : p / m * boost p z + (1 - p / m) * (1 - z) = boost m z := by
    unfold boost
    field_simp
    ring
  simp only [smul_eq_mul, he] at t
  unfold tilt
  refine add_le_add_left (mul_le_mul_of_nonneg_left t hm0.le) _ |>.trans_eq ?_
  field_simp
  ring

theorem tilt_deriv {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z < 1) (j : ℝ) :
    HasDerivAt (fun e ↦ tilt p z (1 - e * j)) (j * charge p z) 0 := by
  have dh := (((hasDerivAt_id' (0 : ℝ)).mul_const j).const_sub 1).fun_inv (by simp)
  have d := ((dh.const_rpow (boost_pos hp hz hz')).const_mul p).add
    ((dh.const_rpow (sub_pos.mpr hz')).const_mul (1 - p))
  convert d using 1
  · rfl
  simp only [charge, zero_mul, sub_zero, one_pow, div_one, inv_one, Real.rpow_one]
  ring

/-- First derivative of the sum of the two tangent bounds.
`y` is the point of tangency and `q` is the blue mass of the pivot. -/
def rate (p j w a b y z q : ℝ) :=
  z * ((1 - q) * (-a - j * log p - w * log (1 - y)) + w * (q - y)) +
  q * (-b + j * charge p z - w * log y) + w * (y - q)

/-- Checkable infinitesimal tradeoff at a cutoff `Q`. -/
def Feasible (p w a b Q : ℝ) : Prop :=
  ∃ y z : ℝ, 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧
    rate p 1 w a b y z Q < 0 ∧ rate p 1 w a b y z 1 < 0

private def major (p j w a b y z q e : ℝ) :=
  z * exp (e * (-a - j * log p - w * log (1 - y))) * (1 - q + e * w * (q - y)) +
  exp (e * (-b - w * log y)) * (q + e * w * (y - q)) * tilt p z (1 - e * j)

private theorem major_deriv {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z < 1)
    (j w a b y q : ℝ) :
    HasDerivAt (major p j w a b y z q) (rate p j w a b y z q) 0 := by
  have t := hasDerivAt_id' (0 : ℝ)
  have d₁ := (((t.mul_const (-a - j * log p - w * log (1 - y))).exp).const_mul z).mul
    (((t.mul_const w).mul_const (q - y)).const_add (1 - q))
  have d₂ := (((t.mul_const (-b - w * log y)).exp).mul
    (((t.mul_const w).mul_const (y - q)).const_add q)).mul (tilt_deriv hp hz hz' j)
  convert d₁.add d₂ using 1
  · rfl
  simp only [rate, Pi.mul_apply, zero_mul, add_zero, exp_zero, sub_zero, mul_one, one_mul]
  have he : tilt p z 1 = 1 := by simpa [tilt] using boost_id hp z
  rw [he]
  ring

private theorem major_zero {p : ℝ} (hp : 0 < p) (j w a b y z q : ℝ) :
    major p j w a b y z q 0 = z + (1 - z) * q := by
  have he : tilt p z 1 = 1 := by simpa [tilt] using boost_id hp z
  simp [major, he]
  ring

/-- The non-infinitesimal inequality for the graph argument. The same positive
gap `δ` works for every permitted pivot. -/
def Local (p j e w a b Q : ℝ) : Prop :=
  ∃ z δ : ℝ, 0 < z ∧ z < 1 ∧ 0 < δ ∧
    ∀ q m : ℝ, Q ≤ q → q ≤ 1 → p ≤ m → m ≤ 1 →
      z * exp (-e * a) * (1 - q) ^ (1 - e * w) * m ^ (1 - e * j) +
      m * exp (-e * b) * q ^ (1 - e * w) * tilt m z (1 - e * j) ^ (1 - e * j) + δ ≤
      m * (z + (1 - z) * q)

private theorem major_bounds {p j e w y z q m : ℝ} (a b : ℝ) (hp : 0 < p)
    (hy : 0 < y) (hy' : y < 1) (hz : 0 < z) (hz' : z < 1)
    (hw : 0 ≤ e * w) (hw' : e * w ≤ 1) (hj : 0 ≤ e * j) (hj' : e * j < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : p ≤ m) (hm' : m ≤ 1) :
    z * exp (-e * a) * (1 - q) ^ (1 - e * w) * m ^ (1 - e * j) +
      m * exp (-e * b) * q ^ (1 - e * w) * tilt m z (1 - e * j) ^ (1 - e * j) ≤
      m * major p j w a b y z q e := by
  have hm0 : 0 < m := hp.trans_le hm
  have h₁ := power_tangent (sub_nonneg.mpr hq') (sub_pos.mpr hy') hw hw'
  have h₂ := power_tangent hq hy hw hw'
  have h₃ : m ^ (1 - e * j) ≤ m * exp (-(e * j) * log p) := by
    rw [Real.rpow_def_of_pos hm0, show log m * (1 - e * j) = log m + -(e * j) * log m
      by ring, exp_add, exp_log hm0]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (log_le_log hp hm) (by linarith))) hm0.le
  have hh := sub_pos.mpr hj'
  have hh' := sub_le_self 1 hj
  have ht := tilt_ge hm0 hm' hz.le hz' hh hh'
  have h₄ := (Real.rpow_le_self_of_one_le ht hh').trans (tilt_le hp hm hz.le hz' hh hh')
  have hp₁ := (Real.rpow_nonneg (sub_nonneg.mpr hq') (1 - e * w)).trans h₁
  have hp₂ := (Real.rpow_nonneg hq (1 - e * w)).trans h₂
  have hp₃ := zero_le_one.trans ht
  unfold major
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ z * exp (-e * a) * (exp (-(e * w) * log (1 - y)) *
          (1 - q + e * w * (1 - y - (1 - q)))) * (m * exp (-(e * j) * log p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₃ (by positivity)
            (mul_nonneg (by positivity) hp₁)
      _ = _ := by
        rw [show e * (-a - j * log p - w * log (1 - y)) =
            -e * a + -(e * w) * log (1 - y) + -(e * j) * log p by ring, exp_add, exp_add]
        ring
  · calc
      _ ≤ m * exp (-e * b) * (exp (-(e * w) * log y) * (q + e * w * (y - q))) *
          tilt p z (1 - e * j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₄
            (Real.rpow_nonneg hp₃ _) (mul_nonneg (by positivity) hp₂)
      _ = _ := by
        rw [show e * (-b - w * log y) = -e * b + -(e * w) * log y by ring, exp_add]
        ring

private theorem major_gap {p j e w a b y z Q : ℝ} (hQ : Q < 1)
    (hl : major p j w a b y z Q e < z + (1 - z) * Q)
    (hr : major p j w a b y z 1 e < z + (1 - z) * 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, Q ≤ q → q ≤ 1 →
      major p j w a b y z q e + d ≤ z + (1 - z) * q := by
  let d := min (z + (1 - z) * Q - major p j w a b y z Q e)
    (z + (1 - z) * 1 - major p j w a b y z 1 e)
  refine ⟨d, lt_min (sub_pos.mpr hl) (sub_pos.mpr hr), fun q hq hq' ↦ ?_⟩
  have u : d ≤ z + (1 - z) * Q - major p j w a b y z Q e := min_le_left _ _
  have v : d ≤ z + (1 - z) * 1 - major p j w a b y z 1 e := min_le_right _ _
  have he : (1 - Q) * major p j w a b y z q e =
      (1 - q) * major p j w a b y z Q e + (q - Q) * major p j w a b y z 1 e := by
    unfold major
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hQ)
  linarith only [he, mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hq)]

private theorem to_local {p j w a b y z Q : ℝ} (hp : 0 < p) (hj : 0 < j) (hw : 0 < w)
    (hy : 0 < y) (hy' : y < 1) (hz : 0 < z) (hz' : z < 1)
    (hQ : 0 ≤ Q) (hQ' : Q < 1)
    (hl : rate p j w a b y z Q < 0) (hr : rate p j w a b y z 1 < 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Local p j e w a b Q := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hj)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)),
    decreases (major_deriv hp hz.le hz' _ _ _ _ _ _) hl,
    decreases (major_deriv hp hz.le hz' _ _ _ _ _ _) hr] with e he hj₀ hw₀ h₁ h₂
  change 0 < e at he
  rw [major_zero hp] at h₁ h₂
  obtain ⟨d, hd, ht⟩ := major_gap hQ' h₁ h₂
  refine ⟨z, p * d, hz, hz', mul_pos hp hd, fun q m hq hq' hm hm' ↦ ?_⟩
  have hh := major_bounds a b hp hy hy' hz hz' (mul_pos he hw).le
    ((lt_div_iff₀ hw).mp hw₀).le (mul_pos he hj).le ((lt_div_iff₀ hj).mp hj₀)
    (hQ.trans hq) hq' hm hm'
  exact (add_le_add hh (mul_le_mul_of_nonneg_right hm hd.le)).trans
    ((mul_add _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_left (ht q hq hq') (hp.le.trans hm)))

/-- Small slack in the pivot mass, followed by a sufficiently small power
parameter, turns the two strict tests into a uniform gain. -/
theorem Feasible.local_gain {p w a b Q : ℝ} (h : Feasible p w a b Q) (hp : 0 < p)
    (hw : 0 < w) (hQ : 0 ≤ Q) (hQ' : Q < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), Local (p - r) (1 + r) e w a b Q := by
  obtain ⟨y, z, hy, hy', hz, hz', h₁, h₂⟩ := h
  have hb : 0 < boost (p - 0) z := by simpa using boost_pos hp hz.le hz'
  have hp₀ : p - 0 ≠ 0 := by simpa using hp.ne'
  have ht (q : ℝ) (hq : rate p 1 w a b y z q < 0) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), rate (p - r) (1 + r) w a b y z q < 0 := by
    have hc : ContinuousAt (fun r ↦ rate (p - r) (1 + r) w a b y z q) 0 := by
      unfold rate charge boost
      unfold boost at hb
      fun_prop (disch := first | exact hp₀ | exact hb.ne')
    exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hq))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    ht Q h₁, ht 1 h₂] with r hr hr' hl hu
  change 0 < r at hr
  exact to_local (sub_pos.mpr hr') (by positivity) hw hy hy' hz hz' hQ hQ' hl hu

end DiagonalRamseyImpl
