module

public import DiagonalRamseyImpl.Closure

/-!
# Integer tests for exponentials

All proposed parameters are integer multiples of a common unit. For a lower
bound on `exp x`, start with the tangent at zero evaluated at `x / 16^11`,
then take eleven sixteenth powers rounding down after each. The integer
comparison certifies a strict inequality without any floating-point premise.
-/

@[expose] public section

namespace DiagonalRamseyImpl.Cert

open Real

/-- All input coefficients have this common denominator. -/
def scale : ℕ := 100000000000

/-- Extra precision for intermediate powers. -/
def prec : ℕ := scale * 16 ^ 11

noncomputable def val (a : ℕ) : ℝ := a / (scale : ℝ)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
theorem prec_pos : 0 < (prec : ℝ) := by
  exact_mod_cast (show 0 < prec by decide +kernel)

theorem val_nn (x : ℕ) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg x) scale_pos.le
theorem val_pos {x : ℕ} (h : 0 < x) : 0 < val x :=
  div_pos (by exact_mod_cast h) scale_pos

theorem val_lt_one {x : ℕ} (h : x < scale) : val x < 1 :=
  (div_lt_one scale_pos).mpr (by exact_mod_cast h)

theorem val_le_one {x : ℕ} (h : x ≤ scale) : val x ≤ 1 :=
  (div_le_one scale_pos).mpr (by exact_mod_cast h)

theorem val_add (x y : ℕ) : val (x + y) = val x + val y := by
  simp [val, add_div]

theorem val_sub {x y : ℕ} (h : y ≤ x) : val (x - y) = val x - val y := by
  simp [val, Nat.cast_sub h, sub_div]

theorem val_scale : val scale = 1 := div_self scale_pos.ne'

theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem val_lt {x y : ℕ} (h : x < y) : val x < val y :=
  div_lt_div_of_pos_right (by exact_mod_cast h) scale_pos

/-- Iterate a rounded power in fixed precision. -/
def power (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => (power x n) ^ 16 / prec ^ 15

private theorem round_le (x : ℕ) :
    ((↑(x ^ 16 / prec ^ 15 : ℕ) : ℝ) / prec) ≤ ((x : ℝ) / prec) ^ 16 := by
  have hp := prec_pos
  have h : (↑(x ^ 16 / prec ^ 15 : ℕ) : ℝ) * (prec : ℝ) ^ 15 ≤ (x : ℝ) ^ 16 := by
    exact_mod_cast Nat.div_mul_le_self (x ^ 16) (prec ^ 15)
  rw [div_pow, div_le_div_iff₀ hp (by positivity)]
  simpa only [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right h hp.le

theorem power_le {x : ℕ} {y : ℝ} (h : (x : ℝ) / prec ≤ 1 + y) (n : ℕ) :
    (power x n : ℝ) / prec ≤ exp ((16 : ℝ) ^ n * y) := by
  induction n with
  | zero =>
    simp only [power, pow_zero, one_mul]
    exact h.trans (by linarith [Real.add_one_le_exp y])
  | succ n ih =>
    rw [power]
    refine (round_le _).trans ((pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) prec_pos.le) ih 16).trans_eq ?_)
    rw [← Real.exp_nat_mul, pow_succ]
    push_cast
    congr 1
    ring

private theorem plus_le (x : ℕ) :
    (power (prec + x) 11 : ℝ) / prec ≤ exp (val x) := by
  have ht : (↑(prec + x) : ℝ) / prec ≤ 1 + (x : ℝ) / prec := by
    rw [Nat.cast_add, add_div, div_self prec_pos.ne']
  refine (power_le ht 11).trans_eq ?_
  unfold val prec
  push_cast
  have := scale_pos
  congr 1
  field_simp
  ring

private theorem minus_le {x : ℕ} (hx : x ≤ prec) :
    (power (prec - x) 11 : ℝ) / prec ≤ exp (-val x) := by
  have ht : (↑(prec - x) : ℝ) / prec ≤ 1 + -((x : ℝ) / prec) := by
    rw [Nat.cast_sub hx, sub_div, div_self prec_pos.ne', sub_eq_add_neg]
  refine (power_le ht 11).trans_eq ?_
  unfold val prec
  push_cast
  have := scale_pos
  congr 1
  field_simp
  ring

/-- Prove `n/d < exp (x/scale)`. -/
def plus (n d x : ℕ) : Bool := decide (n * prec < power (prec + x) 11 * d)

/-- Prove `n/d < exp (-x/scale)`. -/
def minus (n d x : ℕ) : Bool := decide (x ≤ prec ∧ n * prec < power (prec - x) 11 * d)

theorem plus_sound {n d x : ℕ} (h : plus n d x) (hd : 0 < d) :
    (n : ℝ) / d < exp (val x) := by
  apply lt_of_lt_of_le _ (plus_le x)
  apply (div_lt_div_iff₀ (by exact_mod_cast hd) prec_pos).mpr
  exact_mod_cast of_decide_eq_true h

theorem minus_sound {n d x : ℕ} (h : minus n d x) (hd : 0 < d) :
    (n : ℝ) / d < exp (-val x) := by
  obtain ⟨hx, hlt⟩ := of_decide_eq_true h
  apply lt_of_lt_of_le _ (minus_le hx)
  apply (div_lt_div_iff₀ (by exact_mod_cast hd) prec_pos).mpr
  exact_mod_cast hlt

theorem inv_log {n x : ℕ} (h : plus scale n x) (hn : 0 < n) :
    -log (val n) < val x := by
  rw [← log_inv, log_lt_iff_lt_exp (inv_pos.mpr (val_pos hn)), val, inv_div]
  exact plus_sound h hn

theorem log_complement {n x : ℕ} (h : minus (scale - n) scale x) (hn : n < scale) :
    log (1 - val n) < -val x := by
  have ht := minus_sound h (show 0 < scale by decide)
  rw [← val_scale, ← val_sub hn.le]
  exact (log_lt_iff_lt_exp (val_pos (Nat.sub_pos_of_lt hn))).mpr ht

theorem boost_log {p z x : ℕ}
    (h : plus (p * scale + (scale - p) * z) (p * scale) x)
    (hp : 0 < p) (hp' : p < scale) (hz : z < scale) :
    log (boost (val p) (val z)) < val x := by
  have hs : 0 < scale := by decide
  have ht := plus_sound h (Nat.mul_pos hp hs)
  apply (log_lt_iff_lt_exp (boost_pos (val_pos hp) (val_nn _) (val_lt_one hz))).mpr
  refine lt_of_eq_of_lt ?_ ht
  unfold boost val
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp'.le]
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have := scale_pos
  field_simp
  ring

theorem greedy_log {p b : ℕ} (h : plus scale (scale - p) b) (hp : p < scale) :
    exp (-val b) < 1 - val p := by
  have ht := inv_log h (Nat.sub_pos_of_lt hp)
  rw [val_sub hp.le, val_scale] at ht
  exact (lt_log_iff_exp_lt (sub_pos.mpr (val_lt_one hp))).mp (by linarith)

theorem diagonal_log {n d x : ℕ} (h : minus d n x) (hn : 0 < n) (hd : 0 < d) :
    val x < log ((n : ℝ) / d) := by
  have ht := minus_sound h hn
  have hpos : 0 < (d : ℝ) / n := by positivity
  have hl := (log_lt_iff_lt_exp hpos).mpr ht
  rw [← inv_div, log_inv] at hl
  linarith

end DiagonalRamseyImpl.Cert
