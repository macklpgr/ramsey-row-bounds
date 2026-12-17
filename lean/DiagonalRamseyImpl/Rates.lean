module

public import DiagonalRamseyImpl.Fixed

/-! # Exact tests for the two endpoints of the affine majorant -/

@[expose] public section

namespace DiagonalRamseyImpl.Cert

open Real

/-- One weight, its two costs, the tangent and tilt parameters, and five
one-sided bounds for the logarithms in the rate. -/
structure Term where
  w : ℕ
  a : ℕ
  b : ℕ
  y : ℕ
  z : ℕ
  lp : ℕ
  ly : ℕ
  lc : ℕ
  lg : ℕ
  ld : ℕ

namespace Term

/-- Multiply through by the fourth power of the scale. Both sides are
nonnegative, so subtraction of a signed approximation is unnecessary. -/
def test (p q : ℕ) (t : Term) : Bool :=
  decide (t.z * (scale - q) * (scale * t.lp + t.w * t.lc) +
      q * (scale * t.w * t.ly + (p * scale + (scale - p) * t.z) * t.lg) +
      t.w * (scale - t.z) * t.y * scale <
    t.z * (scale - q) * scale * t.a +
      q * (scale ^ 2 * t.b + (scale - p) * (scale - t.z) * t.ld) +
      t.w * (scale - t.z) * q * scale)

def check (p Q : ℕ) (t : Term) : Bool :=
  decide (0 < p ∧ p < scale ∧ Q < scale ∧ 0 < t.w ∧ 0 < t.y ∧ t.y < scale ∧
    0 < t.z ∧ t.z < scale) &&
  plus scale p t.lp && plus scale t.y t.ly && plus scale (scale - t.y) t.lc &&
  plus (p * scale + (scale - p) * t.z) (p * scale) t.lg &&
  minus (scale - t.z) scale t.ld &&
  t.test p Q && t.test p scale

private theorem rate_neg {p q w a b y z lp ly lc lg ld : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hw : 0 < w)
    (hz : 0 < z) (hz' : z < 1)
    (hlp : -log p < lp) (hly : -log y < ly) (hlc : -log (1 - y) < lc)
    (hlg : log (boost p z) < lg) (hld : log (1 - z) < -ld)
    (ht : z * (1 - q) * (lp + w * lc) + q * (w * ly + (p + (1 - p) * z) * lg) +
        w * (1 - z) * y <
      z * (1 - q) * a + q * (b + (1 - p) * (1 - z) * ld) + w * (1 - z) * q) :
    rate p 1 w a b y z q < 0 := by
  have he : p * boost p z = p + (1 - p) * z := by
    unfold boost
    field_simp
    ring
  have hp₀ := sub_pos.mpr hp'
  have hz₀ := sub_pos.mpr hz'
  have hq₀ := sub_nonneg.mpr hq'
  unfold rate charge
  rw [he]
  linarith only [ht,
    mul_le_mul_of_nonneg_left hlp.le (show 0 ≤ z * (1 - q) by positivity),
    mul_le_mul_of_nonneg_left hlc.le (show 0 ≤ z * (1 - q) * w by positivity),
    mul_le_mul_of_nonneg_left hly.le (show 0 ≤ q * w by positivity),
    mul_le_mul_of_nonneg_left hlg.le (show 0 ≤ q * (p + (1 - p) * z) by positivity),
    mul_le_mul_of_nonneg_left hld.le (show 0 ≤ q * (1 - p) * (1 - z) by positivity)]

set_option maxHeartbeats 800000 in
private theorem test_sound {t : Term} {p q : ℕ} (ht : t.test p q)
    (hp : p < scale) (hq : q ≤ scale) (hz : t.z < scale) :
    val t.z * (1 - val q) * (val t.lp + val t.w * val t.lc) +
        val q * (val t.w * val t.ly + (val p + (1 - val p) * val t.z) * val t.lg) +
        val t.w * (1 - val t.z) * val t.y <
      val t.z * (1 - val q) * val t.a +
        val q * (val t.b + (1 - val p) * (1 - val t.z) * val t.ld) +
        val t.w * (1 - val t.z) * val q := by
  have hh := Nat.cast_lt (α := ℝ) |>.mpr (of_decide_eq_true ht)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.le,
    Nat.cast_sub hq, Nat.cast_sub hz.le] at hh
  have := scale_pos
  unfold val
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ (scale : ℝ) ^ 4 by positivity)
  field_simp
  linarith only [hh]

theorem sound {t : Term} {p Q : ℕ} (h : t.check p Q) :
    0 < val p ∧ val p < 1 ∧ val Q < 1 ∧ 0 < val t.w ∧
    Feasible (val p) (val t.w) (val t.a) (val t.b) (val Q) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hp', hQ, hw, hy, hy', hz, hz'⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩,
    h₅⟩, ht⟩, ht'⟩ := h
  have hl := inv_log h₃ (Nat.sub_pos_of_lt hy')
  rw [val_sub hy'.le, val_scale] at hl
  have aux (q : ℕ) (hq : q ≤ scale) (hh : t.test p q) :=
    rate_neg (val_pos hp) (val_lt_one hp') (val_nn _) (val_le_one hq)
      (val_pos hw) (val_pos hz) (val_lt_one hz') (inv_log h₁ hp) (inv_log h₂ hy)
      hl (boost_log h₄ hp hp' hz') (log_complement h₅ hz') (test_sound hh hp' hq hz')
  refine ⟨val_pos hp, val_lt_one hp', val_lt_one hQ, val_pos hw, val t.y, val t.z,
    val_pos hy, val_lt_one hy', val_pos hz, val_lt_one hz', aux Q hQ.le ht, ?_⟩
  simpa only [val_scale] using aux scale le_rfl ht'

end Term

end DiagonalRamseyImpl.Cert
