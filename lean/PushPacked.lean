module
public import PushEnclosure
/- The exact corner checks on a fixed common denominator. -/
@[expose] public section
namespace DiagonalRamseyImpl.Astra.Direct.PushProof
open Push Cert
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

structure Packed where
  z : ℤ
  c : ℤ
  a : ℤ
  b : ℤ
  w : ℤ
  h : ℤ
  d : ℤ
  r : ℤ
  T : ℤ

namespace Packed
def G : ℤ := 100000
def D : ℤ := scale
def R : ℤ := G * D * prec
def F : ℤ := D * (D * G)^16
def L : ℤ := 4*D*G^2*R*F
def V : ℤ := R*D

def eval (P : Packed) : Profile :=
  ⟨P.z/(D:ℚ),P.c/(D:ℚ),P.a/(D:ℚ),P.b/(D:ℚ),P.w/(D:ℚ),P.h/(D:ℚ),P.d/(D:ℚ),P.r/(D:ℚ),P.T/(D:ℚ)⟩
def factor (P : Packed) (s : ℤ) := P.b*(D*G + P.w*s)^16 + P.d*(D*G)^16
def low (P : Packed) (s : ℤ) :=
  if 0 ≤ D*G+P.w*s then P.factor s else P.d * (D*G)^16
def high (P : Packed) (a b : ℤ) := max (P.factor a) (P.factor b)
def coeff (P : Packed) (a b t : ℤ) : ℤ :=
  if a+b < -1000000 then 0 else 99999*P.r*↑(power ((prec : ℤ)+1000000*t).toNat 11)
def err (b : ℤ) : ℤ := 99999*↑(power ((prec : ℤ)+(-190000)*b).toNat 11)

def amount (P : Packed) (c y t s k : ℤ) : ℤ :=
  2*G*F*c*(2*D*(G-t)+(D+P.z)*s)+4*D*G^2*F*y-4*G^2*R*F*P.c-
    2*G*R*F*(P.a+P.h)*s-R*D*k*s^2
def extra := 1440000000*(D*G)^16
def term (P : Packed) (c s : ℤ) : ℤ := c*(D-P.z)-R*(P.a-P.h)-2*P.T*s*D*prec
def test (P : Packed) (c y t s k : ℤ) : Bool :=
  let u := P.amount c y t s k
  decide (0 ≤ k ∧ 0 ≤ u ∧ (P.term c s)^2 * L * F ≤ 4*(k+extra)*u*V^2)
def patch (P : Packed) (a b t : ℤ) : Bool :=
  let f := P.test (P.coeff a b t) (err b) t
  let lo := P.low a
  let hi := P.high a b
  f a lo && f a hi && f b lo && f b hi
def grid (P : Packed) (a : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | v :: vs => P.patch a v.1 v.2 && (decide (204800000 ≤ v.1) || P.grid v.1 vs)

theorem gd : 0 < (G : ℚ) := by decide +kernel
theorem dd : 0 < (D : ℚ) := by decide +kernel
theorem rr : 0 < (R : ℚ) := by decide +kernel
theorem ff : 0 < (F : ℚ) := by decide +kernel
theorem ll : 0 < (L : ℚ) := by decide +kernel
theorem vv : 0 < (V : ℚ) := by decide +kernel
theorem pp : 0 < (prec : ℚ) := by decide +kernel
theorem point (s : ℤ) : Profile.point s = (s : ℚ) / G := by simp [Profile.point, G]

theorem factor_eq (P : Packed) (s : ℤ) :
    (P.factor s : ℚ) / F = P.eval.factorQ (Profile.point s) := by
  have hd := dd
  have hg := gd
  rw [Profile.factorQ,point]
  unfold factor eval F
  push_cast
  field_simp

theorem low_eq (P : Packed) (s : ℤ) :
    (P.low s : ℚ) / F = P.eval.low (Profile.point s) := by
  have hd := dd
  have hg := gd
  have h : 0 ≤ 1 + P.eval.w * Profile.point s ↔ 0 ≤ D*G+P.w*s := by
    rw [point]; unfold eval
    field_simp
    exact_mod_cast Iff.rfl
  simp only [Profile.low,low,h]
  split
  · exact factor_eq P s
  · unfold eval F
    push_cast
    field_simp

theorem high_eq (P : Packed) (a b : ℤ) :
    (P.high a b : ℚ) / F = P.eval.high (Profile.point a) (Profile.point b) := by
  rw [Profile.high,← factor_eq,← factor_eq, high, Int.cast_max]
  rcases le_total (P.factor a : ℚ) (P.factor b : ℚ) with h | h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h ff.le)]
  · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h ff.le)]

theorem power_eq (v : ℤ) (z : ℚ) (h : (v : ℚ) = z * scale) :
    (↑(power ((prec : ℤ)+v).toNat 11) : ℚ) / prec = expQ z := by
  have hq : (prec : ℚ) + z * scale = (((prec : ℤ) + v : ℤ) : ℚ) := by
    rw [← h]; push_cast; rfl
  simp only [expQ,hq,Int.floor_intCast]

theorem coeff_eq (P : Packed) (a b t : ℤ) :
    (P.coeff a b t : ℚ)/R = P.eval.slope ((Profile.point a+Profile.point b)/2) (Profile.point t) := by
  have h : (↑(1000000*t : ℤ) : ℚ) = Profile.point t * scale := by
    unfold Profile.point scale; push_cast; ring
  have ht : (a : ℚ) + b < -1000000 ↔ a+b < -1000000 := by exact_mod_cast Iff.rfl
  have hz : (Profile.point a+Profile.point b)/2 < -5 ↔ a+b < -1000000 := by
    rw [← ht]; unfold Profile.point; constructor <;> intro h0 <;> linarith
  simp only [coeff,Profile.slope,hz,← power_eq _ _ h]
  split
  · simp
  · have hd := dd
    have hp := pp
    unfold eval R G
    push_cast
    norm_num
    field_simp

theorem err_eq (b : ℤ) : (err b : ℚ) / R = Profile.error (Profile.point b) := by
  have h : (↑(-190000*b : ℤ) : ℚ) = (-0.19 * Profile.point b) * scale := by
    unfold Profile.point scale; push_cast; norm_num; ring
  simp only [err,Profile.error,← power_eq _ _ h]
  have hp := pp
  unfold R G D scale
  push_cast
  norm_num
  field_simp

theorem amount_eq (P : Packed) (c y t s k : ℤ) :
    (P.amount c y t s k : ℚ)/L =
      (c : ℚ)/R*(1-Profile.point t+(1+P.eval.z)*Profile.point s/2) + (y:ℚ)/R -
        P.eval.C - (P.eval.A + P.eval.A') * Profile.point s/2 - (k:ℚ)/F*Profile.point s^2/4 := by
  have hd := dd
  have hg := gd
  have hr := rr
  have hf := ff
  rw [point,point]
  unfold amount eval L
  push_cast
  field_simp
  ring

theorem term_eq (P : Packed) (c s : ℤ) :
    (P.term c s : ℚ)/V = (c : ℚ)/R*(1-P.eval.z) - (P.eval.A - P.eval.A') -
      2*P.eval.T*Profile.point s := by
  rw [point]
  unfold term eval V R
  have hp := pp
  have hd := dd
  have hg := gd
  push_cast
  field_simp

theorem extra_eq (k : ℤ) : ((k+extra : ℤ):ℚ) / F = (k:ℚ)/F + 0.0144 := by
  rw [Int.cast_add, add_div]
  have h : (extra : ℚ)/F = 0.0144 := by decide +kernel
  rw [h]

theorem test_eq (P : Packed) (c y t s k : ℤ) :
    P.test c y t s k ↔ P.eval.corner ((c:ℚ)/R) (Profile.point t) ((y:ℚ)/R)
      (Profile.point s) ((k:ℚ)/F) := by
  have hf := ff
  have hl := ll
  have hv := vv
  simp only [Profile.corner,test,decide_eq_true_eq,← amount_eq,← term_eq,← extra_eq]
  rw [le_div_iff₀ hf,le_div_iff₀ hl, zero_mul, zero_mul]
  refine and_congr (by exact_mod_cast Iff.rfl) (and_congr (by exact_mod_cast Iff.rfl) ?_)
  rw [div_pow, mul_div_assoc' (4 : ℚ) ((k+extra : ℤ) : ℚ), div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm (F:ℚ) (L:ℚ),← mul_assoc]
  exact_mod_cast Iff.rfl

theorem patch_eq (P : Packed) (a b t : ℤ) :
    P.patch a b t ↔ P.eval.patch (Profile.point a) (Profile.point b) (Profile.point t) := by
  simp only [patch,Profile.patch,Bool.and_eq_true,test_eq,low_eq,high_eq,err_eq,coeff_eq]

theorem grid_sound {P : Packed} {a : ℤ} {vs : List (ℤ × ℤ)}
    (h : P.grid a vs) : P.eval.grid (Profile.point a) vs := by
  induction vs generalizing a with
  | nil => contradiction
  | cons v vs ih =>
    simp only [grid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,patch_eq] at h
    rw [Profile.grid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨h.1,h.2.imp ?_ ih⟩
    intro hg
    have hp : (204800000 : ℚ) ≤ v.1 := by exact_mod_cast hg
    unfold Profile.point; linarith

theorem start (P : Packed) {Q : Profile} {vs : List (ℤ × ℤ)}
    (hq : P.eval = Q) (h : P.grid (-204800000) vs) : Q.grid (-2048) vs := by
  subst Q
  have hs := grid_sound h
  rwa [show Profile.point (-204800000) = -2048 by decide +kernel] at hs
end Packed
#print axioms Packed.start
end DiagonalRamseyImpl.Astra.Direct.PushProof
