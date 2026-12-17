/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushSymmetry
public import DiagonalRamseyImpl.Fixed

/-!
# Checking prices for a two-colour degree interval

For the three unrestricted tests a uniform bound suffices.
Only the weighted sum of the two move prices requires sharp estimates.
-/

@[expose] public section

namespace DiagonalRamseyImpl.Cert.Pushh

open Real DiagonalRamseyImpl.Push


/-- Small excess on each column power, in units of `1 / scale`. -/
def excess := 100000

theorem excess_val : val excess = 0.000001 := by norm_num [val, excess, scale]

private theorem budget {ω : Plan} {p q J K u v L : ℝ} (hz : Admissible ω L)
    (hp : 0.16 ≤ p) (hq : 0.16 ≤ q) (hj : 0 ≤ J) (hk : 0 ≤ K) (hj' : J ≤ 5.63) (hk' : K ≤ 5.63)
    (hm : exp (-u + full p J + partialCost q K ω.blue) +
      ω.weight * exp (-v + full q K + partialCost p J ω.red) ≤ L)
    (hn : exp (-v + full q K + partialCost p J ω.blue) +
      ω.weight * exp (-u + full p J + partialCost q K ω.red) ≤ L) :
    Prices ω L p q J K u v := by
  have h₁ : -log 0.16 < 1.84 := by
    have hh := inv_log (n := 16000000000) (x := 184000000000) (by decide +kernel) (by decide)
    norm_num [val, scale] at hh
    norm_num
    exact hh
  have h₂ : log 1.19 ≤ 0.19 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.19)]
  have he : exp 11.45 ≤ 100000 := by
    have hh := diagonal_log (n := 100000) (d := 1) (x := 1145000000000)
      (by decide +kernel) (by decide) (by decide)
    norm_num [val, scale] at hh
    exact ((lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100000)).mp (by norm_num; exact hh)).le
  have bound {x t : ℝ} (hx : 0.16 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 5.63) :
      full x t ≤ 5.63 * 1.84 + 0.000001 := by
    unfold full
    rw [neg_mul, ← mul_neg]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left
      ((neg_le_neg (log_le_log (by norm_num) hx)).trans h₁.le) ht).trans
      (mul_le_mul_of_nonneg_right ht' (by norm_num))) _
  have ha := mul_le_mul_of_nonneg_left h₂ hj
  have hb := mul_le_mul_of_nonneg_left h₂ hk
  refine ⟨hz, hm, hn, le_trans (exp_le_exp.mpr ?_) he, le_trans (exp_le_exp.mpr ?_) he,
    le_trans (exp_le_exp.mpr ?_) he⟩
  · linarith only [bound hp hj hj', hb, hk']
  · linarith only [bound hq hk hk', ha, hj']
  · linarith only [ha, hb, hj', hk']

/-- Upper bounds for the two logarithms depending on a density. -/
structure Logs where
  inv : ℕ
  boost : ℕ

def Logs.check (p z : ℕ) (d : Logs) :=
  decide (16000000000 ≤ p ∧ p < scale) && plus scale p d.inv &&
    plus (p * scale + (scale - p) * z) (p * scale) d.boost

structure Logs.Valid (p z : ℕ) (d : Logs) : Prop where
  lower : 0.16 ≤ val p
  upper : p < scale
  full : -log (val p) ≤ val d.inv
  partialLog : log (DiagonalRamseyImpl.boost (val p) (val z)) ≤ val d.boost

theorem Logs.sound {p z : ℕ} {d : Logs} (h : d.check p z) (hz : z < scale) :
    d.Valid p z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hp'⟩,hi⟩,hb⟩ := h
  have hp₀ : 0 < p := by omega
  exact ⟨(by norm_num [val, scale] : (0.16 : ℝ) ≤ val 16000000000).trans (val_mono hp),
    hp', (inv_log hi hp₀).le, (boost_log hb hp₀ hp' hz).le⟩

/-- A price r with exp(-d) < r. -/
structure Price where
  r : ℕ
  d : ℕ

/-- Clear four factors of the scale in the exponent comparison. -/
def Price.check (j k a q z ld : ℕ) (x y : Logs) (t : Price) : Bool :=
  decide (0 < t.r ∧
    (j + excess) * x.inv * scale ^ 2 +
      (k + excess) * (q * scale + (scale - q) * z) * y.boost +
      (3 * excess + t.d) * scale ^ 3 ≤
    j * a * scale ^ 2 + (k + excess) * (scale - q) * (scale - z) * ld) &&
    plus scale t.r t.d

private lemma Price.algebra {j k a q z ld : ℕ} {x y : Logs} {t : Price}
    (h : t.check j k a q z ld x y) (hq : q < scale) (hz : z < scale) :
    val (j + excess) * val x.inv +
      val (k + excess) * (val q + (1 - val q) * val z) * val y.boost +
      (3 * val excess + val t.d) ≤
    val j * val a + val (k + excess) * (1 - val q) * (1 - val z) * val ld := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := (Nat.cast_le (α := ℝ)).mpr h.1.2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hq.le,
    Nat.cast_sub hz.le] at hh
  have := scale_pos
  unfold val
  push_cast
  field_simp
  linarith only [hh]

theorem Price.sound {p q j k a z ld w : ℕ} {x y : Logs} {t : Price}
    (h : t.check j k a q z ld x y) (hz : z < scale)
    (hd : minus (scale - z) scale ld) (hx : x.Valid p w) (hy : y.Valid q z) :
    exp (-(val j * val a) + full (val p) (val (j + excess)) +
      partialCost (val q) (val (k + excess)) (val z)) ≤ val t.r := by
  have hh := Price.algebra h hy.upper hz
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq : 0 < val q := by linarith [hy.lower]
  have hq' := sub_pos.mpr (val_lt_one hy.upper)
  have hz' := sub_pos.mpr (val_lt_one hz)
  have hz₀ := val_nn z
  have he : val q * boost (val q) (val z) = val q + (1 - val q) * val z := by
    unfold boost
    field_simp
    ring
  have hd' := log_complement hd hz
  have hj := val_nn (j + excess)
  have hk := val_nn (k + excess)
  apply le_of_lt
  rw [← lt_log_iff_exp_lt (val_pos h.1.1)]
  unfold full partialCost charge
  rw [he]
  rw [excess_val] at hh
  linarith only [hh, inv_log h.2 h.1.1,
    mul_le_mul_of_nonneg_left hx.full hj,
    mul_le_mul_of_nonneg_left hy.partialLog
      (show 0 ≤ val (k + excess) * (val q + (1 - val q) * val z) by positivity),
    mul_le_mul_of_nonneg_left hd'.le
      (show 0 ≤ val (k + excess) * (1 - val q) * (1 - val z) by positivity)]


/-- The two prices evaluated at one extreme of a degree interval. -/
structure Single where
  x : Logs
  y : Logs
  red : Price
  blue : Price

/-- A pair of partial tilts, a relative multiplier for the blue move,
a price limit and two bounds on the logarithms of the complements. -/
structure Offer where
  red : ℕ
  blue : ℕ
  ratio : ℕ
  limit : ℕ
  lr : ℕ
  lb : ℕ
deriving DecidableEq

noncomputable def Offer.plan (t : Offer) : Plan := ⟨val t.red, val t.blue, val t.ratio⟩

structure Offer.Valid (t : Offer) : Prop where
  red : t.red < scale
  blue : t.blue < scale
  lr : minus (scale - t.red) scale t.lr
  lb : minus (scale - t.blue) scale t.lb
  price : Admissible t.plan (val t.limit)

def Single.check (p q j k a b : ℕ) (t : Offer) (e : Single) : Bool :=
  e.x.check p t.red && e.y.check q t.blue &&
    e.red.check j k a q t.blue t.lb e.x e.y &&
    e.blue.check k j b p t.red t.lr e.y e.x &&
    decide (scale * e.red.r + t.ratio * e.blue.r ≤ scale * t.limit)

theorem Single.sound {p q j k a b : ℕ} {t : Offer} {e : Single}
    (h : e.check p q j k a b t) (ht : t.Valid) :
    0.16 ≤ val p ∧ 0.16 ≤ val q ∧
    exp (-(val j * val a) + full (val p) (val (j + excess)) +
      partialCost (val q) (val (k + excess)) (val t.blue)) +
    val t.ratio * exp (-(val k * val b) + full (val q) (val (k + excess)) +
      partialCost (val p) (val (j + excess)) (val t.red)) ≤ val t.limit := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,hr⟩,hb⟩,hs⟩ := h
  have ha := Logs.sound hx ht.red
  have hc := Logs.sound hy ht.blue
  refine ⟨ha.lower, hc.lower, ?_⟩
  refine (add_le_add (Price.sound hr ht.blue ht.lb ha hc)
    (mul_le_mul_of_nonneg_left (Price.sound hb ht.red ht.lr hc ha) (val_nn _))).trans ?_
  have hi := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_add, Nat.cast_mul] at hi
  have := scale_pos
  unfold val
  field_simp
  linarith only [hi]

structure Endpoint where
  primary : Single
  reflected : Single

def Endpoint.check (p q j k a b : ℕ) (t : Offer) (e : Endpoint) : Bool :=
  e.primary.check p q j k a b t && e.reflected.check q p k j b a t

theorem Endpoint.sound {p q j k a b : ℕ} {t : Offer} {e : Endpoint}
    (h : e.check p q j k a b t) (ht : t.Valid)
    (hj : val (j + excess) ≤ 5.63) (hk : val (k + excess) ≤ 5.63) :
    0.16 ≤ val p ∧ 0.16 ≤ val q ∧
    Prices t.plan (val t.limit) (val p) (val q) (val j + val excess) (val k + val excess)
      (val j * val a) (val k * val b) := by
  rw [check, Bool.and_eq_true] at h
  obtain ⟨hp,hq,hm⟩ := Single.sound h.1 ht
  rw [← val_add,← val_add]
  exact ⟨hp,hq,budget ht.price hp hq (val_nn _) (val_nn _) hj hk hm (Single.sound h.2 ht).2.2⟩

structure PairOffer where
  light : Offer
  heavy : Offer
deriving DecidableEq

noncomputable def PairOffer.plan (t : PairOffer) : Pair :=
  ⟨t.light.plan,t.heavy.plan,val t.heavy.limit⟩

structure PairOffer.Valid (t : PairOffer) : Prop where
  shared : Shared t.plan (val t.light.limit)
  light : t.light.Valid
  heavy : t.heavy.Valid

structure PairEnd where
  light : Endpoint
  heavy : Endpoint

def PairEnd.check (p q j k a b : ℕ) (t : PairOffer) (e : PairEnd) : Bool :=
  e.light.check p q j k a b t.light && e.heavy.check p q j k a b t.heavy

theorem PairEnd.sound {p q j k a b : ℕ} {t : PairOffer} {e : PairEnd}
    (h : e.check p q j k a b t) (ht : t.Valid)
    (hj : val (j + excess) ≤ 5.63) (hk : val (k + excess) ≤ 5.63) :
    0.16 ≤ val p ∧ 0.16 ≤ val q ∧
    PairPrices t.plan (val t.light.limit) (val p) (val q) (val j + val excess) (val k + val excess)
      (val j * val a) (val k * val b) := by
  rw [check, Bool.and_eq_true] at h
  obtain ⟨hp,hq,hm⟩ := Endpoint.sound h.1 ht.light hj hk
  exact ⟨hp,hq,ht.shared,hm,(Endpoint.sound h.2 ht.heavy hj hk).2.2⟩

end DiagonalRamseyImpl.Cert.Pushh
