/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushCorrelation

/-!
# Uniform column costs at an admissible pivot

A positive tilt is controlled by its two-point relative entropy. For the
negative test a bound on the maximum multiplier suffices.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


/-- Costs in the logarithm for a clique step and a partial tilt. -/
def full (p J : ℝ) := -J * log p + 0.000001
def partialCost (p J θ : ℝ) := J * charge p θ + 0.000002

/-- Conditions on the common finite row power. -/
structure Ready (H : ℕ) (h J a p θ : ℝ) : Prop where
  large : 1e36 ≤ (H : ℝ)
  index : 0 < a
  index' : a ≤ 1
  loss : 0 < 1 - h
  loss' : 2 * (1 - h) ≤ a
  match_pow : (1 - h) * H = J
  lower : 0.16 ≤ p
  upper : p ≤ 1
  positive : 0 ≤ θ
  lt_one : θ < 1
  partial_bound : DiagonalRamseyImpl.tilt p θ h ≤ exp ((J * charge p θ + 0.000001) / H)
  correct_bound : exp ((H : ℝ) * (15 * (2 * (1 - h) / a) ^ 2)) ≤ 1 + 1e-36

variable {ι : Type} {h p J a θ : ℝ} {μ : ι → ℝ} {X : Finset ι} {H : ℕ}

namespace Ready

variable (b : Ready H h J a p θ)

include b

theorem pos : 0 < (H : ℝ) := by linarith [b.large]
theorem hpos : 0 < h := by linarith [b.loss', b.index']
theorem hlt : h < 1 := by linarith [b.loss]
theorem ppos : 0 < p := by linarith [b.lower]

theorem corrected {ν : ι → ℝ} {Y : Finset ι} (hf : Spread ν Y a)
    (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1) :
    ((∑ i ∈ Y, ν i * correct ν Y h i ^ h⁻¹) ^ h) ^ H ≤ 1 + 1e-36 := by
  have hc := hf.correct_test hn hw b.index b.index' b.loss b.loss'
  rw [sub_sub_cancel] at hc
  have he := b.correct_bound
  rw [exp_nat_mul] at he
  refine le_trans (pow_le_pow_left₀ (by
    exact Real.rpow_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hn i)
      (Real.rpow_nonneg (correct_nn hn Y _ i) _)) _) ?_ H) he
  refine (Real.rpow_le_rpow (sum_nonneg fun i _ ↦ mul_nonneg (hn i)
    (Real.rpow_nonneg (correct_nn hn Y _ i) _)) hc b.hpos.le).trans ?_
  exact Real.rpow_le_self_of_one_le (one_le_exp_iff.mpr (by positivity)) b.hlt.le

end Ready

namespace Layer

variable {A : Layer ι h} {v : ι}

/-- A pivot whose ordinary and powered column probabilities nearly agree. -/
structure Good (A : Layer ι h) (H : ℕ) (p : ℝ) (v : ι) : Prop where
  nonneg : ∀ j, 0 ≤ A.ν j
  unit : ∑ j ∈ A.Y, A.ν j = 1
  high : p ≤ A.mass v
  base : p ≤ A.d
  close : |A.diff H v| ≤ 0.000001

namespace Good

variable (g : A.Good H p v) (b : Ready H h J a p θ)

include g b

theorem mpos : 0 < A.mass v := b.ppos.trans_le g.high

theorem tbound : A.prob v ≤ (1 + 0.000001 / H) * A.mass v := by
  have hh := b.pos
  have h := (div_le_iff₀ (g.mpos b)).mp (abs_le.mp g.close).2
  field_simp
  linarith

theorem nonnegative {u : ℝ} (hl : -0.19 ≤ u) (hr : u ≤ 1) (j : ι) :
    0 ≤ A.tilt v u j := by
  have hm := g.mpos b
  have ha := b.lower.trans g.high
  have hx := div_nonneg (link_nonneg A.G v j) hm.le
  have hy : link A.G v j / A.mass v ≤ 25 / 4 :=
    (div_le_iff₀ hm).mpr (by linarith [link_le A.G v j])
  unfold tilt centered
  rcases le_total 0 u with hu | hu <;> nlinarith

theorem cap {u B : ℝ} (hu : |u| ≤ 1) (hf : ∀ i, 0 ≤ A.tilt v u i)
    (hb : 0 < B) (hB : ∀ i, A.tilt v u i ≤ B) :
    A.cost (A.tilt v u) ^ H ≤ exp (J * log B + 0.000001) := by
  have hh := b.hpos
  have hH := b.pos
  have hm := g.mpos b
  have he : ∑ i ∈ A.Y, A.ν i * A.tilt v u i = 1 + u * A.diff H v / H := by
    calc
      _ = ∑ i ∈ A.Y, (A.ν i + u * ((A.ν i * link A.G v i) / A.mass v - A.ν i)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        unfold tilt centered
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div, g.unit, diff, prob]
        field_simp
  have he' : ∑ i ∈ A.Y, A.ν i * A.tilt v u i ≤ exp (0.000001 / H) := by
    rw [he, add_comm]
    refine le_trans ?_ (add_one_le_exp _)
    have h : u * A.diff H v ≤ 0.000001 := (le_abs_self (u * A.diff H v)).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans g.close)
    gcongr
  have hl : 0 ≤ h⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hh).mpr b.hlt.le)
  have hc : ∑ i ∈ A.Y, A.ν i * (A.tilt v u i) ^ h⁻¹ ≤
      exp (0.000001 / H) * B ^ (h⁻¹ - 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hb.le _))
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := Real.rpow_le_rpow (hf i) (hB i) hl
    have hr : (A.tilt v u i) ^ h⁻¹ = A.tilt v u i * (A.tilt v u i) ^ (h⁻¹ - 1) := by
      nth_rw 1 [show h⁻¹ = 1 + (h⁻¹ - 1) by ring]
      rw [Real.rpow_add' (hf i) (by linarith [inv_pos.mpr hh]), Real.rpow_one]
    rw [hr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (mul_nonneg (g.nonneg i) (hf i))
  refine le_trans (pow_le_pow_left₀ (A.cost_nn g.nonneg hf) (Real.rpow_le_rpow
    (sum_nonneg fun i _ ↦ mul_nonneg (g.nonneg i) (Real.rpow_nonneg (hf i) _)) hc hh.le) H) ?_
  rw [Real.rpow_def_of_pos hb, ← exp_add, ← exp_mul, ← exp_nat_mul, exp_le_exp, ← b.match_pow]
  field_simp
  nlinarith [b.hlt]

theorem cost_full : A.cost (A.tilt v 1) ^ H ≤ exp (full p J) := by
  have hm := g.mpos b
  have hp := b.ppos
  have h : ∀ i, A.tilt v 1 i ≤ p⁻¹ := by
    intro i
    unfold tilt centered
    rw [one_mul, add_sub_cancel, ← one_div]
    exact div_le_div₀ zero_le_one (link_le ..) hp g.high
  have hh := g.cap b (u := 1) (by norm_num)
    (g.nonnegative b (by norm_num) le_rfl) (inv_pos.mpr hp) h
  rwa [Real.log_inv, mul_neg, ← neg_mul] at hh

theorem cost_negative : A.cost (A.tilt v (-0.19)) ^ H ≤ exp (J * log 1.19 + 0.000001) := by
  refine g.cap b (by norm_num) (g.nonnegative b le_rfl (by norm_num)) (by norm_num) ?_
  intro i
  unfold tilt centered
  linarith only [div_nonneg (link_nonneg A.G v i) (g.mpos b).le]

theorem cost_partial : A.cost (A.tilt v θ) ^ H ≤ exp (partialCost p J θ) := by
  have hm := g.mpos b
  have hh := b.hpos
  have hH := b.pos
  have hle := b.hlt.le
  let c := boost (A.mass v) θ ^ h⁻¹
  let d := (1 - θ : ℝ) ^ h⁻¹
  let t := 1 + 0.000001 / (H : ℝ)
  let Z := DiagonalRamseyImpl.tilt p θ h
  have hθ := b.positive
  have htθ := b.lt_one
  have hd : 0 ≤ d := Real.rpow_nonneg (by linarith) _
  have hcd : d ≤ c := Real.rpow_le_rpow (sub_nonneg.mpr htθ.le)
    (le_add_of_nonneg_right (by positivity)) (by positivity)
  have he : ∑ j ∈ A.Y, A.ν j * (A.tilt v θ j) ^ h⁻¹ =
      d + A.prob v * (c - d) := by
    calc
      _ = ∑ j ∈ A.Y, (A.ν j * d + A.ν j * link A.G v j * (c - d)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : A.G.Adj v j
        · have hz : A.tilt v θ j = boost (A.mass v) θ := by
            simp only [tilt, centered, link, hj, ↓reduceIte, boost]
            ring
          simp only [hz, c, link, hj, ↓reduceIte]; ring
        simp [tilt, centered, link, hj, d, sub_eq_add_neg]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, g.unit, one_mul, prob]
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hZ : 1 ≤ Z := tilt_ge b.ppos b.upper hθ htθ hh hle
  have hu : d + A.prob v * (c - d) ≤ t * Z := by
    have hc := mul_le_mul_of_nonneg_right (g.tbound b) (sub_nonneg.mpr hcd)
    have h₁ := tilt_le b.ppos g.high (z := θ) hθ htθ hh hle
    have h₂ : A.mass v * c + (1 - A.mass v) * d ≤ Z := h₁
    have h₃ : A.prob v * (c - d) ≤ t * A.mass v * (c - d) := hc
    linarith only [h₃, mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans ht),
      mul_le_mul_of_nonneg_right ht hd]
  have hb : A.cost (A.tilt v θ) ≤ t * Z := by
    unfold cost
    refine le_trans (Real.rpow_le_rpow (sum_nonneg fun j _ ↦ mul_nonneg (g.nonneg j)
      (Real.rpow_nonneg (g.nonnegative b (by linarith) htθ.le j) _))
      (he.trans_le hu) hh.le) ?_
    exact Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le ht hZ) hle
  have ht' : t ≤ exp (0.000001 / H) := by
    unfold t
    rw [add_comm]
    exact add_one_le_exp _
  have hx := hb.trans (mul_le_mul ht' b.partial_bound (zero_le_one.trans hZ) (exp_pos _).le)
  refine (pow_le_pow_left₀ (A.cost_nn g.nonneg (g.nonnegative b (by linarith) htθ.le))
    hx H).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  unfold partialCost
  field_simp
  ring

end Good
end Layer

/-- The order of quantifiers matters. The row power may depend on the
target slopes, but all subsequent estimates are uniform over graph sizes. -/
theorem eventually_ready (hj : 0 < J) (ha : 0 < a) (ha' : a ≤ 1) (hp : 0.16 ≤ p)
    (hp' : p ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ < 1) : ∀ᶠ H : ℕ in atTop, Ready H (1 - (H : ℝ)⁻¹ * J) J a p θ := by
  have hp0 : 0 < p := by linarith
  let L := J * charge p θ + 0.000001
  have he : HasDerivAt (fun e ↦ tilt p θ (1 - e * J) - exp (e * L))
      (J * charge p θ - L) 0 := by
    have hu := tilt_deriv hp0 hθ hθ' J
    have hv := (((hasDerivAt_id' (0 : ℝ)).mul_const L).exp)
    simpa only [zero_mul, exp_zero, one_mul, Pi.sub_def] using hu.sub hv
  have hl := decreases he (by unfold L; linarith)
  have hc : Continuous (fun e : ℝ ↦ exp (e * (15 * (2 * J / a) ^ 2))) := by fun_prop
  have hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), exp (e * (15 * (2 * J / a) ^ 2)) < 1 + 1e-36 :=
    hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * (e * J) < a :=
    (show Continuous (fun e : ℝ ↦ 2 * (e * J)) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using ha))
  have hh : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually hl, hh.eventually hz, hh.eventually hs,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1e36)]
    with H ht hu hv hH
  have hpos : (0 : ℝ) < H := by linarith
  refine ⟨hH, ha, ha', by rw [sub_sub_cancel]; positivity,
    by rw [sub_sub_cancel]; exact hv.le, by rw [sub_sub_cancel]; field_simp, hp, hp', hθ, hθ', ?_, ?_⟩
  · have hid : tilt p θ 1 = 1 := by simpa [tilt] using boost_id hp0 θ
    simp only [zero_mul, sub_zero, hid, exp_zero, sub_self] at ht
    rw [div_eq_inv_mul]
    exact (sub_neg.mp ht).le
  rw [sub_sub_cancel, show (H : ℝ) * (15 * (2 * ((H : ℝ)⁻¹ * J) / a) ^ 2) =
    (H : ℝ)⁻¹ * (15 * (2 * J / a) ^ 2) by field_simp]
  exact hu.le


end DiagonalRamseyImpl.Push
