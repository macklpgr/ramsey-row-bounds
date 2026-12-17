/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushKernels
public import DiagonalRamseyImpl.Fixed

/-!
# Enclosing the two-colour correlation test

For s = x + y, bound the factor of xy on a short interval in s.
Use a tangent to the exponential. The residual is quadratic in x - y,
concave in s at fixed factor and affine in the factor at fixed s.
Thus four rational discriminant tests suffice per interval.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


open DiagonalRamseyImpl.Cert

/-- The main move and three unrestricted perturbations. -/
def combine (z r : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  r * f x (z * y) + 1e-11 * (f x (-0.19 * y) + f (-0.19 * x) y) +
    1e-11 * f (-0.19 * x) (-0.19 * y)

def envelope (z r x y : ℝ) : ℝ :=
  0.99999 * (r * exp (x + z * y) + 1e-11 * exp (-0.19 * (x + y)))

private def mix (t a b : ℝ) := t * a + (1 - t) * b

private theorem mix_of_between {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t a b := by
  rcases (ha.trans hb).eq_or_lt with he | he
  · exact ⟨1, zero_le_one, le_rfl, by simp [mix, ha.antisymm (hb.trans he.ge)]⟩
  have h := sub_pos.mpr he
  refine ⟨(b - x) / (b - a), div_nonneg (sub_nonneg.mpr hb) h.le,
    (div_le_one h).mpr (by linarith), ?_⟩
  unfold mix
  field_simp
  ring

def expQ (t : ℚ) : ℚ :=
  power ⌊(prec : ℚ) + t * scale⌋.toNat 11 / (prec : ℚ)

private theorem expQ_le (t : ℚ) : (expQ t : ℝ) ≤ exp t := by
  let k := ⌊(prec : ℚ) + t * scale⌋
  have he : expQ t = (power k.toNat 11 : ℚ) / prec := rfl
  rw [he, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rcases le_total 0 k with hk | hk
  · have hh : (k.toNat : ℝ) ≤ (prec : ℝ) + (t : ℝ) * scale := by
      have hp : (k.toNat : ℚ) ≤ (prec : ℚ) + t * scale := by
        have hcast : (k.toNat : ℚ) = (k : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hk
        exact hcast.trans_le (Int.floor_le _)
      simpa using (Rat.cast_le (K := ℝ)).mpr hp
    have h : (k.toNat : ℝ) / prec ≤ 1 + (t : ℝ) / 16 ^ 11 := by
      apply (div_le_iff₀ prec_pos).mpr
      refine hh.trans_eq ?_
      unfold prec
      push_cast
      ring
    exact (power_le h 11).trans_eq (by congr 1; field_simp)
  have he0 : k.toNat = 0 := Int.toNat_eq_zero.mpr hk
  rw [he0, show power 0 11 = 0 by decide +kernel, Nat.cast_zero, zero_div]
  exact (exp_pos _).le

namespace Profile

private def slack (P : Profile) (c t y s k d : ℝ) : ℝ :=
  c * (1 - t + (1 + P.z) * s / 2) + y - P.C - (P.A + P.A') * s / 2 - k * s ^ 2 / 4 +
    (c * (1 - P.z) - (P.A - P.A') - 2*P.T*s) * d / 2 + (k+0.0144) * d ^ 2 / 4

private theorem between {P : Profile} {c t y a b r u s k d : ℝ}
    (hs : a ≤ s) (hs' : s ≤ b) (hk : r ≤ k) (hk' : k ≤ u) (hp : 0 ≤ k)
    (h₁ : 0 ≤ P.slack c t y a r d) (h₂ : 0 ≤ P.slack c t y a u d)
    (h₃ : 0 ≤ P.slack c t y b r d) (h₄ : 0 ≤ P.slack c t y b u d) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨v,hv,hv',he⟩ := mix_of_between hk hk'
  have step (x : ℝ) (h : 0 ≤ P.slack c t y x r d) (h' : 0 ≤ P.slack c t y x u d) :
      0 ≤ P.slack c t y x k d := by
    rw [he]
    refine (add_nonneg (mul_nonneg hv h) (mul_nonneg (sub_nonneg.mpr hv') h')).trans_eq ?_
    unfold slack mix
    ring
  obtain ⟨w,hw,hw',hs⟩ := mix_of_between hs hs'
  rw [hs]
  have hi := add_nonneg (mul_nonneg hw (step a h₁ h₂))
    (mul_nonneg (sub_nonneg.mpr hw') (step b h₃ h₄))
  refine hi.trans ?_
  unfold slack mix
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) hp)
    (sq_nonneg (a - b))]

def corner (P : Profile) (c t y s k : ℚ) : Bool :=
  let u := c * (1 - t + (1 + P.z) * s / 2) + y - P.C - (P.A + P.A') * s / 2 - k * s ^ 2 / 4
  decide (0 ≤ k ∧ 0 ≤ u ∧ (c * (1 - P.z) - (P.A - P.A') - 2*P.T*s) ^ 2 ≤ 4 * (k+0.0144) * u)

private theorem quadratic {u k b : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (he : b ^ 2 ≤ 4 * k * u) (d : ℝ) : 0 ≤ u + b * d / 2 + k * d ^ 2 / 4 := by
  rcases hk.eq_or_lt with h | h
  · have hb : b = 0 := by rw [← h] at he; nlinarith
    simpa [← h, hb] using hu
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * k by positivity)
  linarith only [he, sq_nonneg (k * d + b)]

private theorem corner_le {P : Profile} {c t y s k : ℚ} (h : P.corner c t y s k) (d : ℝ) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨hk,hu,he⟩ := of_decide_eq_true h
  have hh := (Rat.cast_le (K := ℝ)).mpr he
  have hp := (Rat.cast_le (K := ℝ)).mpr hu
  simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofScientific] at hh hp
  exact quadratic (add_nonneg (Rat.cast_nonneg.mpr hk) (by norm_num)) hp hh d

def factorQ (P : Profile) (s : ℚ) : ℚ := P.B * (1 + P.w * s) ^ 16 + P.D

def low (P : Profile) (a : ℚ) : ℚ :=
  if 0 ≤ 1 + P.w * a then P.factorQ a else P.D

def high (P : Profile) (a b : ℚ) : ℚ := max (P.factorQ a) (P.factorQ b)

private lemma factor_cast (P : Profile) (s : ℚ) : (P.factorQ s : ℝ) = P.factor s := by
  simp [factorQ, factor]

private lemma factor_range {P : Profile} {a b : ℚ} {s : ℝ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D) (hs : a ≤ s) (hs' : s ≤ b) :
    (P.low a : ℝ) ≤ P.factor s ∧ P.factor s ≤ P.high a b ∧ 0 ≤ P.factor s := by
  have hd' : (P.D : ℝ) ≤ P.factor s := le_add_of_nonneg_left (mul_nonneg hb (Even.pow_nonneg (by decide : Even 16) _))
  have he (x : ℝ) : P.factor x = (P.B : ℝ) * |1 + P.w * x| ^ 16 + P.D := by
    rw [factor, (show Even (16 : ℕ) by decide).pow_abs]
  have hl := add_le_add_right (mul_le_mul_of_nonneg_left hs hw) (1 : ℝ)
  have hr := add_le_add_right (mul_le_mul_of_nonneg_left hs' hw) (1 : ℝ)
  refine ⟨?_, ?_, hd.trans hd'⟩
  · unfold low
    split
    · rename_i h
      rw [factor_cast, factor, factor]
      have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
      push_cast at h'
      exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h' hl _) hb) _
    exact hd'
  · rw [high, Rat.cast_max, factor_cast, factor_cast, he, he, he]
    rcases le_total 0 (1 + P.w * s) with h | h
    · apply le_max_of_le_right
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg h).le.trans (hr.trans (le_abs_self _))) _) hb
    · apply le_max_of_le_left
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonpos h).le.trans
          ((neg_le_neg hl).trans (neg_le_abs _))) _) hb

def slope (P : Profile) (m t : ℚ) := if m < -5 then 0 else 0.99999 * P.r * expQ t

def error (b : ℚ) := 0.99999 * 1e-11 * expQ (-0.19 * b)

def patch (P : Profile) (a b t : ℚ) : Bool :=
  let m := (a + b) / 2
  let test := P.corner (P.slope m t) t (error b)
  test a (P.low a) && test a (P.high a b) && test b (P.low a) && test b (P.high a b)

private theorem tangent {P : Profile} (hr : (1 : ℝ) ≤ P.r) (m t : ℚ) (x : ℝ) :
    (P.slope m t : ℝ) * (1 - t + x) ≤ 0.99999 * ((P.r : ℝ) * exp x) := by
  have hr' : (0 : ℝ) < P.r := lt_of_lt_of_le zero_lt_one hr
  unfold slope
  split
  · rw [Rat.cast_zero, zero_mul]
    positivity
  have hp : (0 : ℝ) ≤ expQ t := by unfold expQ; positivity
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofScientific, mul_assoc, ← mul_assoc 0.99999]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (expQ t : ℝ) * exp (x - t) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (x - t)]) hp
    _ ≤ exp t * exp (x - t) := mul_le_mul_of_nonneg_right (expQ_le _) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_sub_cancel]

private theorem error_le {b : ℚ} {s : ℝ} (h : s ≤ b) :
    (error b : ℝ) ≤ 0.99999 * 1e-11 * exp (-0.19 * s) := by
  simp only [error, Rat.cast_mul, Rat.cast_ofScientific]
  refine mul_le_mul_of_nonneg_left ((expQ_le _).trans ?_) (by norm_num)
  rw [exp_le_exp, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofScientific]
  linarith

private theorem patch_le {P : Profile} {x y : ℝ} {a b t : ℚ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D)
    (hr : (1 : ℝ) ≤ P.r) (h : P.patch a b t)
    (hx : a ≤ x + y) (hy : x + y ≤ b) :
    P.C + P.poly x y ≤ envelope P.z P.r x y := by
  simp only [patch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  obtain ⟨hk,hk',hp⟩ := factor_range hb hw hd hx hy
  have hu := between hx hy hk hk' hp (corner_le h₁ (x - y)) (corner_le h₂ _)
    (corner_le h₃ _) (corner_le h₄ _)
  let m := (a + b) / 2
  change 0 ≤ P.slack (P.slope m t) t (error b) (x + y) _ (x - y) at hu
  unfold poly basePoly envelope
  unfold slack at hu
  linarith only [hu, tangent hr m t (x + P.z * y), error_le hy]

/-- Endpoints and tangent parameters are supplied in units of 10⁻⁵. -/
def point (v : ℤ) : ℚ := v / 100000

def grid (P : Profile) (a : ℚ) : List (ℤ × ℤ) → Bool
  | [] => false
  | v :: vs =>
    P.patch a (point v.1) (point v.2) && (decide (2048 ≤ point v.1) || P.grid (point v.1) vs)

private lemma grid_le {P : Profile} {x y : ℝ} {a : ℚ} {vs : List (ℤ × ℤ)}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D)
    (hr : (1 : ℝ) ≤ P.r) (h : P.grid a vs)
    (hx : a ≤ x + y) (hy : x + y ≤ 2048) :
    P.C + P.poly x y ≤ envelope P.z P.r x y := by
  induction vs generalizing a with
  | nil => simp [grid] at h
  | cons v vs ih =>
    simp only [grid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, ht⟩ := h
    rcases le_total (x + y) (point v.1 : ℝ) with h | h
    · exact patch_le hb hw hd hr hp hx h
    rcases ht with ht | ht
    · exact patch_le hb hw hd hr hp hx (hy.trans (by exact_mod_cast ht))
    exact ih ht h

/-- Conditions for the compact comparison and elementary growth bounds. -/
structure Valid (P : Profile) : Prop where
  zlo : (0.13 : ℝ) ≤ P.z
  zhi : (P.z : ℝ) < 1
  clo : (0 : ℝ) ≤ P.C
  chi : (P.C : ℝ) ≤ 1
  alo : (0 : ℝ) ≤ P.A
  ahi : (P.A : ℝ) ≤ 1
  blo : (0 : ℝ) ≤ P.B
  bhi : (P.B : ℝ) ≤ 1
  alo' : (0 : ℝ) ≤ P.A'
  ahi' : (P.A' : ℝ) ≤ 1
  dlo : (0 : ℝ) ≤ P.D
  dhi : (P.D : ℝ) ≤ 1
  rlo : (1 : ℝ) ≤ P.r
  wlo : (0 : ℝ) ≤ P.w
  whi : (P.w : ℝ) ≤ 0.25
  tlo : (-1 : ℝ) ≤ P.T
  thi : (P.T : ℝ) ≤ 1
  compact : ∀ {x y : ℝ}, |x| ≤ 1024 → |y| ≤ 1024 →
    P.C + P.poly x y ≤ envelope P.z P.r x y

def check (P : Profile) (vs : List (ℤ × ℤ)) : Bool :=
  decide (0.13 ≤ P.z ∧ P.z < 1 ∧ 0 ≤ P.C ∧ P.C ≤ 1 ∧ 0 ≤ P.A ∧ P.A ≤ 1 ∧
    0 ≤ P.B ∧ P.B ≤ 1 ∧ 0 ≤ P.A' ∧ P.A' ≤ 1 ∧ 0 ≤ P.D ∧ P.D ≤ 1 ∧ 1 ≤ P.r ∧
    0 ≤ P.w ∧ P.w ≤ 0.25 ∧ -1 ≤ P.T ∧ P.T ≤ 1) && P.grid (-2048) vs

theorem check_sound {P : Profile} {vs : List (ℤ × ℤ)} (h : P.check vs) : P.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hz',hc,hc',ha,ha',hb,hb',hf,hf',hd,hd',hr,hw,hw',hw₁,hw₂⟩,ht⟩ := h
  have hb₀ : (0 : ℝ) ≤ P.B := by exact_mod_cast hb
  have hw₀ : (0 : ℝ) ≤ P.w := by exact_mod_cast hw
  have hd₀ : (0 : ℝ) ≤ P.D := by exact_mod_cast hd
  have hr₀ : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb₀, ?_, ?_, ?_, hd₀, ?_, hr₀, hw₀, ?_, ?_, ?_, ?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr hz
  · exact_mod_cast hz'
  · exact_mod_cast hc
  · exact_mod_cast hc'
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb'
  · exact_mod_cast hf
  · exact_mod_cast hf'
  · exact_mod_cast hd'
  · simpa using (Rat.cast_le (K := ℝ)).mpr hw'
  · exact_mod_cast hw₁
  · exact_mod_cast hw₂
  · intro x y hx hy
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    obtain ⟨hd,hu⟩ := abs_le.mp hy
    apply grid_le hb₀ hw₀ hd₀ hr₀ ht
    · push_cast
      linarith
    · linarith

end Profile

/-- Each layer has its own partial tilt. The blue move is assigned
a relative weight when adding the two prices. -/
structure Plan where
  red : ℝ
  blue : ℝ
  weight : ℝ

/-- Both orientations admit the same polynomial comparison. -/
def Admissible (ω : Plan) (L : ℝ) : Prop :=
  ∃ (P : Profile) (z r : ℚ), P.Valid ∧ (P.turn z r).Valid ∧ (P.r : ℝ) = 1 ∧
    (P.z : ℝ) = ω.blue ∧ (z : ℝ) = ω.red ∧ (r : ℝ) = ω.weight ∧ L ≤ 1 ∧ P.A' = P.A ∧ (P.T : ℝ) ≤ 0 ∧
    (9/550 : ℝ) ≤ 240 * P.B * (P.w : ℝ)^2

theorem Admissible.bounds {ω : Plan} {L : ℝ} (h : Admissible ω L) :
    0 ≤ ω.red ∧ ω.red < 1 ∧ 0 ≤ ω.blue ∧ ω.blue < 1 ∧ 0 ≤ ω.weight ∧ L ≤ 1 := by
  obtain ⟨P,z,r,hP,hQ,_,hb,ha,hr,hl,_⟩ := h
  rw [← hb, ← ha, ← hr]
  exact ⟨le_trans (by norm_num) hQ.zlo, hQ.zhi, le_trans (by norm_num) hP.zlo,
    hP.zhi, le_trans zero_le_one hQ.rlo, hl⟩

structure Pair where
  light : Plan
  heavy : Plan
  margin : ℝ

def Shared (ω : Pair) (L : ℝ) : Prop :=
  ∃ (P : Profile) (z r : ℚ) (Q : Profile) (z' r' : ℚ),
    P.Valid ∧ (P.turn z r).Valid ∧ (P.r : ℝ) = 1 ∧
    (P.z : ℝ) = ω.light.blue ∧ (z : ℝ) = ω.light.red ∧ (r : ℝ) = ω.light.weight ∧
    L + 0.000808 ≤ P.C ∧ P.A' = P.A ∧ (P.T : ℝ) = -0.0018 ∧
    (9/550 : ℝ) ≤ 240 * P.B * (P.w : ℝ)^2 ∧
    Q.Valid ∧ (Q.turn z' r').Valid ∧ (Q.r : ℝ) = 1 ∧
    (Q.z : ℝ) = ω.heavy.blue ∧ (z' : ℝ) = ω.heavy.red ∧ (r' : ℝ) = ω.heavy.weight ∧
    ω.margin - 0.00038 ≤ Q.C ∧ Q.A' = P.A ∧ (Q.T : ℝ) = -0.0072 ∧
    Q.A = P.A ∧ Q.B = P.B ∧ Q.w = P.w ∧ Q.D = P.D

end DiagonalRamseyImpl.Push
