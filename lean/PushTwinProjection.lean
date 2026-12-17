/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushBands

/-!
# From the two-colour induction to degree bands

Take all column weights equal to one. Each row in the band gives a
positive contribution on both sides. The large row power is fixed before
the common additive constant in the Ramsey bounds.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {Γ : Set (ℝ × ℝ)} {X S : Finset ι} {G : SimpleGraph ι}
    {p q r t U V h h' J K τ σ η ξ u z c d C ε : ℝ} {H k m : ℕ}

private theorem lower {i : ι} (hi : i ∈ X) (hd : Degrees G X S r) (hr : p < r)
    (h : ℝ) (H : ℕ) :
    ((r - p) * S.card) ^ H ≤ ((side G p h S).weight 1).part H i := by
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le) (by positivity))
  apply le_max_of_le_left
  simp only [Layer.base, Layer.raw, Layer.weight, side, Pi.one_apply, Real.one_rpow, one_mul, mul_one,
    sum_sub_distrib, sum_link, sum_const, nsmul_eq_mul]
  linarith only [hd i hi]

private theorem band_lower {Y Z : Finset ι} {M : ℝ} (hx : ε * M ≤ X.card)
    (hd : Degrees G X Y r) (hd' : Degrees Gᶜ X Z t) (hr : p < r) (ht : q < t)
    {D : ℝ} (hj : Joint H X (side G p h Y) (side Gᶜ q h' Z) D) :
    ε * M * (((r - p) * Y.card) ^ H * ((t - q) * Z.card) ^ H) ≤
      D * ((Y.card : ℝ) ^ h) ^ H * ((Z.card : ℝ) ^ h') ^ H := by
  have ha := hj 1 1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  have heq : ∀ a b : ℝ, ∀ F : SimpleGraph ι, ∀ S : Finset ι,
      (side F a b S).norm H 1 = ((S.card : ℝ) ^ b) ^ H := by
    intro a b F S
    simp [Layer.norm, side]
  rw [heq, heq] at ha
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr ht
  refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) (le_trans ?_ ha)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul (lower hi hd hr h H) (lower hi hd' ht h' H) (by positivity) (Layer.part_nn ..)

private theorem projected {M Y Z L : ℝ} (hM : 0 < M) (hY : 0 < Y) (hZ : 0 < Z)
    (he : 0 < ε) (hr : p < r) (ht : q < t)
    (ha : (1 - h) * H = τ + η) (hb : (1 - h') * H = σ + ξ)
    (h₀ : ε * M * (((r - p) * Y) ^ H * ((t - q) * Z) ^ H) ≤
      exp L * Y ^ η * Z ^ ξ * (Y ^ h) ^ H * (Z ^ h') ^ H) :
    log M + τ * log Y + σ * log Z ≤ L - log ε - (H : ℝ) * (log (r - p) + log (t - q)) := by
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr ht
  have hlog := log_le_log (by positivity) h₀
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow] at hlog
  simp only [Real.log_rpow hY, Real.log_rpow hZ] at hlog
  linarith only [hlog, congrArg (fun x ↦ x * log Y) ha, congrArg (fun x ↦ x * log Z) hb]

/-- Terminal bounds for all reachable column sets. The offsets may depend on
the starting position, but stay fixed throughout the descent. -/
def Terminal (D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop) (a c b d : ℝ) : Prop :=
  ∀ X Y Z k m, D X Y Z k m →
    (Y.card : ℝ) ≤ exp (a * k + c) ∧ (Z.card : ℝ) ≤ exp (b * m + d)

private theorem terminal {Y Z : Finset ι} {a b : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hx : (Y.card : ℝ) ≤ exp (a * k + c)) (hy : (Z.card : ℝ) ≤ exp (b * m + d)) :
    (Y.card : ℝ) ^ (τ + η) * (Z.card : ℝ) ^ (σ + ξ) ≤
      cap (τ * a) (σ * b) (τ * c + σ * d + max (τ * a) (σ * b) - log 0.00001) η ξ k m Y Z *
      (0.00001 * exp (-max (τ * a) (σ * b))) := by
  have h₁ := Real.rpow_le_rpow (by positivity) hx hτ.le
  have h₂ := Real.rpow_le_rpow (by positivity) hy hσ.le
  rw [Real.rpow_add_of_nonneg (by positivity) hτ.le hη.le,
    Real.rpow_add_of_nonneg (by positivity) hσ.le hξ.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  have he : exp (a * k + c) ^ τ * exp (b * m + d) ^ σ =
      exp (τ * a * k + σ * b * m + (τ * c + σ * d + max (τ * a) (σ * b) - log 0.00001)) *
        (0.00001 * exp (-max (τ * a) (σ * b))) := by
    nth_rw 2 [← Real.exp_log (by norm_num : (0 : ℝ) < 0.00001)]
    rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  unfold cap
  linarith only [congrArg (fun x ↦ x * (Y.card : ℝ) ^ η * (Z.card : ℝ) ^ ξ) he]

/-- The two columns may have different sizes and may differ from the row
set. The additive loss depends only on the numerical parameters. -/
theorem joint_log {ω : Pair} {a b L₀ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hp : 0.16 ≤ p) (hp' : p ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hr : p < r) (ht : q < t)
    (prices : PairPrices ω L₀ p q (τ + η) (σ + ξ) (τ * a) (σ * b)) (hε : 0 < ε) :
    ∃ L : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι}
      {D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop} {c d M : ℝ} {X Y Z : Finset ι} {k m : ℕ},
      Stable G D → Terminal D a c b d → D X Y Z k m → 0 < M → 0 < (Y.card : ℝ) → 0 < (Z.card : ℝ) →
      ε * M ≤ X.card → Degrees G X Y r → Degrees Gᶜ X Z t →
      log M + τ * log Y.card + σ * log Z.card ≤ τ * (a * k + c) + σ * (b * m + d) + L := by
  let α := η / (2 * (τ + η))
  let β := ξ / (2 * (σ + ξ))
  have ha₀ : 0 < α := by unfold α; positivity
  have hb₀ : 0 < β := by unfold β; positivity
  have ha₁ : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb₁ : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨hθ,hθ',hφ,hφ',_,_⟩ := prices.light.valid.bounds
  obtain ⟨gθ,gθ',gφ,gφ',_,_⟩ := prices.heavy.valid.bounds
  obtain ⟨H, ⟨e₁,e₂,e₃,e₄⟩, f₁,f₂,f₃,f₄⟩ := (((eventually_ready (add_pos hτ hη) ha₀ ha₁ hp hp' hθ hθ').and
    ((eventually_ready (add_pos hσ hξ) hb₀ hb₁ hq hq' hφ hφ').and
      ((eventually_ready (add_pos hτ hη) ha₀ ha₁ hp hp' hφ hφ').and
        (eventually_ready (add_pos hσ hξ) hb₀ hb₁ hq hq' hθ hθ')))).and
    ((eventually_ready (add_pos hτ hη) ha₀ ha₁ hp hp' gθ gθ').and
    ((eventually_ready (add_pos hσ hξ) hb₀ hb₁ hq hq' gφ gφ').and
      ((eventually_ready (add_pos hτ hη) ha₀ ha₁ hp hp' gφ gφ').and
        (eventually_ready (add_pos hσ hξ) hb₀ hb₁ hq hq' gθ gθ'))))).exists
  have he : 2 * α * (τ + η) = η := by unfold α; field_simp
  have hf : 2 * β * (σ + ξ) = ξ := by unfold β; field_simp
  let δ := min ((r - p) / 2) 1
  let γ := min ((t - q) / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hγ : 0 < γ := lt_min (by linarith) zero_lt_one
  have hpr : p + δ < r := by linarith only [hr, show δ ≤ (r - p) / 2 from min_le_left ..]
  have hqt : q + γ < t := by linarith only [ht, show γ ≤ (t - q) / 2 from min_le_left ..]
  let W := (δ * γ) ^ H
  have hw : 0 < W := by unfold W; positivity
  refine ⟨max (τ * a) (σ * b) - log 0.00001 - log (ε * W) -
    (H : ℝ) * (log (r - (p + δ)) + log (t - (q + γ))), ?_⟩
  intro ι _ _ G D c d M X Y Z k m hd hc g hM hY hZ hx h₁ h₂
  have hj := descent e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ prices he hf hη hξ hd
    (fun X Y Z k m g ↦ terminal hτ hσ hη hξ (hc X Y Z k m g).1 (hc X Y Z k m g).2) g
  have hl := band_lower hx h₁ h₂ hpr hqt (hj δ γ hδ hγ (min_le_right ..) (min_le_right ..))
  unfold cap at hl
  have hh := mul_le_mul_of_nonneg_right hl hw.le
  conv_rhs at hh => rw [mul_right_comm _ _ W, mul_right_comm _ _ W, div_mul_cancel₀ _ hw.ne']
  have h' := projected hM hY hZ (mul_pos hε hw) hpr hqt e₁.match_pow e₂.match_pow
    (by convert hh using 1; ring)
  linarith only [h']

/-- Application of the simultaneous descent, with independent column slopes. -/
theorem joint_band {ω : Pair} {L₀ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hp : 0.16 ≤ p) (hp' : p ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hr : p < r) (ht : q < t)
    (ha : Supported Γ (u / τ) c) (hb : Supported Γ (z / σ) d)
    (prices : PairPrices ω L₀ p q (τ + η) (σ + ξ) u z)
    (hu : u + σ * d ≤ (1 + τ + σ) * U) (hz : z + τ * c ≤ (1 + τ + σ) * V) :
    Band Γ r t U V := by
  intro ε hε L
  have hu' := mul_div_cancel₀ u hτ.ne'
  have hz' := mul_div_cancel₀ z hσ.ne'
  obtain ⟨B,hB⟩ := joint_log (a := u / τ) (b := z / σ) hτ hσ hη hξ hp hp' hq hq' hr ht
    (by rwa [hu', hz']) hε
  filter_upwards [eventually_ge_atTop (B + (1 + τ + σ) * L)] with C hC
  intro n G hfit X S k m hk hm hs hx hd hd'
  rcases eq_or_ne S ∅ with h | h
  · rw [h, card_empty, Nat.cast_zero]; exact (exp_pos _).le
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have g : Arena G X S S k m m k :=
    ⟨hk.mono (union_subset hs Subset.rfl), hm.mono (union_subset hs Subset.rfl), hm, hk⟩
  have ha' := ha C G hfit
  have hb' := hb C Gᶜ hfit.swap
  have hc : Terminal (fun X Y Z i j ↦ Arena G X Y Z i j m k) (u / τ) (c * m + C) (z / σ) (d * k + C) := by
    intro X Y Z i j f
    rw [← add_assoc, ← add_assoc]
    exact ⟨ha' Y i m (f.red.mono subset_union_right) f.onY,
      hb' Z j k (f.blue.mono subset_union_right) (by simpa using f.onZ)⟩
  have hl := hB (arena_stable G m k) hc g hN hN hN hx hd hd'
  apply (log_le_iff_le_exp hN).mp
  apply le_of_mul_le_mul_left _ (show 0 < 1 + τ + σ by positivity)
  linarith only [hl, hC, congrArg (fun x : ℝ ↦ x * k) hu', congrArg (fun x : ℝ ↦ x * m) hz',
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg m)]

end DiagonalRamseyImpl.Push
