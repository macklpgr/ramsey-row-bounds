/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushTwinProjection

/-!
# The extreme degree bands suffice by convexity

The partial cost is a relative entropy. Its affine supporting functions
and convexity of the exponential reduce the final numerical checks to
the endpoints of an interval, even for unequal column powers.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ω : Plan} {θ L p q r s x y a b J K u z U V τ σ η ξ c d : ℝ} {Γ : Set (ℝ × ℝ)}

private def minorant (θ p d : ℝ) :=
  (p + (1 - p) * θ) * (log d + 1) - p * d +
    (1 - p) * (1 - θ) * log (1 - θ)

private lemma minorant_le (ht : 0 ≤ θ) (ht' : θ < 1) (hp : 0 < p) {d : ℝ} (hd : 0 < d) :
    minorant θ p d ≤ charge p θ := by
  have hb := boost_pos hp ht ht'
  have he : p * boost p θ = p + (1 - p) * θ := by unfold boost; field_simp; ring
  have hl := log_le_sub_one_of_pos (div_pos hd hb)
  rw [log_div hd.ne' hb.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl (mul_pos hp hb).le
  rw [mul_sub, mul_sub, mul_assoc p (boost p θ) (d / _), mul_div_cancel₀ _ hb.ne'] at hh
  unfold minorant charge
  rw [← he]
  linarith only [hh]

theorem charge_convex (ht : 0 ≤ θ) (ht' : θ < 1) (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (hx : x = a * p + b * q) (hx' : 0 < x) :
    charge x θ ≤ a * charge p θ + b * charge q θ := by
  have hd := boost_pos hx' ht ht'
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (minorant_le ht ht' hp hd) ha)
    (mul_le_mul_of_nonneg_left (minorant_le ht ht' hq hd) hb))
  have he : x * boost x θ = x + (1 - x) * θ := by unfold boost; field_simp; ring
  have hc : charge x θ = minorant θ x (boost x θ) := by
    unfold charge minorant
    rw [he]; ring
  rw [hc]
  unfold minorant
  subst x
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

private theorem move_convex (ht : 0 ≤ θ) (ht' : θ < 1) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1)
    (hx : x = a * p + b * r) (hy : y = a * q + b * s)
    (hy' : 0 < y) (hj : 0 < J) (hk : 0 < K) (u : ℝ) :
    exp (-u + full x J + partialCost y K θ) ≤
      a * exp (-u + full p J + partialCost q K θ) + b * exp (-u + full r J + partialCost s K θ) := by
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hr) ha hb he
  simp only [smul_eq_mul, ← hx] at hl
  have hd := charge_convex ht ht' hq hs ha hb he hy hy'
  refine le_trans ?_ (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb he)
  rw [exp_le_exp]
  simp only [smul_eq_mul, full, partialCost]
  linarith only [mul_le_mul_of_nonneg_left hl hj.le, mul_le_mul_of_nonneg_left hd hk.le,
    congrArg (fun w ↦ w * (-u + 0.000003)) he]

private theorem full_le (hp : 0 < p) (hx : p ≤ x) (hj : 0 < J) : full x J ≤ full p J :=
  add_le_add_left (mul_le_mul_of_nonpos_left (log_le_log hp hx) (neg_nonpos.mpr hj.le)) _

/-- Two endpoint checks cover the entire segment. -/
theorem Prices.between (h₀ : Prices ω L p q J K u z) (h₁ : Prices ω L r s J K u z)
    (hp : 0 < p) (hs : 0 < s) (hpr : p < r) (hj : 0 < J) (hk : 0 < K)
    (heq : p + q = r + s) (hx : p ≤ x) (hy : s ≤ y) (hsum : x + y = p + q) :
    Prices ω L x y J K u z := by
  have hx' := hp.trans_le hx
  have hy' := hs.trans_le hy
  have hr := hp.trans hpr
  have hq : 0 < q := by linarith
  have hl := full_le hp hx hj
  have hh := full_le hs hy hk
  refine ⟨h₀.valid, ?_, ?_, (exp_le_exp.mpr (add_le_add_left hl _)).trans h₀.first,
    (exp_le_exp.mpr (add_le_add_right hh _)).trans h₁.second, h₀.last⟩
  all_goals
    let a := (r - x) / (r - p)
    let b := (x - p) / (r - p)
    have hden := sub_pos.mpr hpr
    have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have he : a + b = 1 := by unfold a b; field_simp; ring
    have hx₀ : x = a * p + b * r := by unfold a b; field_simp; ring
    have hy₀ : y = a * q + b * s := by
      linarith only [hsum, hx₀, congrArg (fun w ↦ w * (p + q)) he, congrArg (fun w ↦ b * w) heq]
    obtain ⟨hr₁,hr₂,ht,ht',hw,_⟩ := h₀.valid.bounds
  · have hm := move_convex ht ht' hp hq hr hs ha hb he hx₀ hy₀ hy' hj hk u
    have hn := move_convex hr₁ hr₂ hq hp hs hr ha hb he hy₀ hx₀ hx' hk hj z
    linarith only [hm, mul_le_mul_of_nonneg_left hn hw, congrArg (fun w ↦ w * L) he, mul_le_mul_of_nonneg_left h₀.moves ha,
      mul_le_mul_of_nonneg_left h₁.moves hb]
  · have hm := move_convex hr₁ hr₂ hp hq hr hs ha hb he hx₀ hy₀ hy' hj hk u
    have hn := move_convex ht ht' hq hp hs hr ha hb he hy₀ hx₀ hx' hk hj z
    linarith only [hn, mul_le_mul_of_nonneg_left hm hw, congrArg (fun w ↦ w * L) he, mul_le_mul_of_nonneg_left h₀.other ha,
      mul_le_mul_of_nonneg_left h₁.other hb]

theorem PairPrices.between {ωpair : Pair} (h₀ : PairPrices ωpair L p q J K u z)
    (h₁ : PairPrices ωpair L r s J K u z) (hp : 0 < p) (hs : 0 < s)
    (hpr : p < r) (hj : 0 < J) (hk : 0 < K) (heq : p + q = r + s)
    (hx : p ≤ x) (hy : s ≤ y) (hsum : x + y = p + q) :
    PairPrices ωpair L x y J K u z :=
  ⟨h₀.shared,h₀.light.between h₁.light hp hs hpr hj hk heq hx hy hsum,
    h₀.heavy.between h₁.heavy hp hs hpr hj hk heq hx hy hsum⟩

/-- Sweep the range of red degrees from `p` to `r` in steps of size `e`. -/
theorem wide {ωpair : Pair} {e : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ) (he : 0 < e)
    (hp : 0.16 ≤ p) (hs : 0.16 ≤ s) (hpr : p < r)
    (heq : p + q = r + s) (hgap : p + q + 3 * e < 1)
    (h₀ : PairPrices ωpair L p q (τ + η) (σ + ξ) u z) (h₁ : PairPrices ωpair L r s (τ + η) (σ + ξ) u z)
    (ha : Supported Γ (u / τ) c) (hb : Supported Γ (z / σ) d)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hcost : u + σ * d ≤ (1 + τ + σ) * U) (hcost' : z + τ * c ≤ (1 + τ + σ) * V) :
    Band Γ (p + e) (s + e) U V := by
  have one : ∀ x y v w : ℝ, p ≤ x → s ≤ y → x + y = p + q → x < v → y < w →
      Band Γ v w U V := by
    intro x y v w hx hy hh hr ht
    exact joint_band hτ hσ hη hξ (hp.trans hx) (by linarith) (hs.trans hy) (by linarith)
      hr ht ha hb (h₀.between h₁ (by linarith) (by linarith) hpr (add_pos hτ hη)
        (add_pos hσ hξ) heq hx hy hh) hcost hcost'
  obtain ⟨m, hm⟩ := exists_nat_gt ((r - p) / e)
  suffices ∀ x : ℝ, p ≤ x → x ≤ r → r - x ≤ m * e → Band Γ (x + e) (s + e) U V from
    this p le_rfl hpr.le ((div_lt_iff₀ he).mp hm).le
  clear hm
  induction m with
  | zero =>
    intro x hx hx' h
    simp only [Nat.cast_zero, zero_mul] at h
    exact one r s _ _ hpr.le le_rfl heq.symm (by linarith) (by linarith)
  | succ m ih =>
    intro x hx hx' h
    rcases lt_or_ge (r - x) e with hl | hl
    · exact one r s _ _ hpr.le le_rfl heq.symm (by linarith) (by linarith)
    push_cast at h
    exact (ih (x + e) (by linarith) (by linarith) (by linarith)).join
      (one x (p + q - x) _ (p + q - x + e) hx (by linarith) (by ring)
        (by linarith) (by linarith)) hu hv (by linarith)

end DiagonalRamseyImpl.Push
