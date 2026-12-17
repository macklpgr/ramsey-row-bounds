module

public import DiagonalRamseyImpl.Projection

/-!
# Closing finitely many affine Ramsey bounds simultaneously

Interpolate a density estimate with a proposed global line. At lower
density, use one greedy step in the other colour.
This reduces the common additive constant by a uniform positive amount.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

variable {Γ : Set (ℝ × ℝ)} {A B a b u v p θ : ℝ}

theorem supported_of_mem (hx : (a,b) ∈ Γ) : Supported Γ a b :=
  fun _ _ _ hf ↦ (hf (a,b) hx).1

theorem Supported.swap (h : Supported Γ a b) : Supported Γ b a := by
  intro C n G hf S k l hk hl
  have ht := h C Gᶜ hf.swap S l k hl (by simpa using hk)
  rwa [add_comm (a * l)] at ht

theorem mix_exp {N r t C L : ℝ} {k l : ℕ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ A)
    (hb : θ * v + (1 - θ) * b ≤ B)
    (h₁ : N ≤ exp (u * k + v * l + C - r)) (h₂ : N ≤ exp (a * k + b * l + C - t))
    (hL : L ≤ θ * r + (1 - θ) * t) : N ≤ exp (A * k + B * l + C - L) := by
  rcases le_or_gt N 0 with hn | hn
  · exact hn.trans (exp_pos _).le
  apply (log_le_iff_le_exp hn).mp
  have hp := sub_nonneg.mpr hθ'
  linarith only [mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hn).mpr h₁) hθ,
    mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hn).mpr h₂) hp, hL,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg l)]

theorem Supported.mix (h₁ : Supported Γ u v) (h₂ : Supported Γ a b)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ A)
    (hb : θ * v + (1 - θ) * b ≤ B) : Supported Γ A B := by
  intro C n G hf S k l hk hl
  simpa only [sub_zero] using mix_exp (C := C) (k := k) (l := l) (N := S.card)
    (L := 0) (r := 0) (t := 0) hθ hθ' ha hb
    (by simpa using h₁ C G hf S k l hk hl) (by simpa using h₂ C G hf S k l hk hl)
    (by simp)

/-- A fixed positive decrement is available for all large common constants. -/
def Improves (Γ : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    Fits Γ G C → Plane G (C - δ) a b

private theorem greedy {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {C δ : ℝ} {k l : ℕ} (h : Plane G C A B) (hp : exp (δ - B) ≤ 1 - p)
    (hk : Avoid G S k) (hl : Avoid Gᶜ S l) (hd : ¬ Dense G S p) :
    (S.card : ℝ) ≤ exp (A * k + B * l + (C - δ)) := by
  obtain ⟨i, hi, hbig⟩ := blue_large hd
  cases l with
  | zero => exact (Nat.not_lt_zero _ hl.pos).elim
  | succ l =>
    have hnb := h _ k l (hk.mono nb_sub) (hl.step hi)
    apply le_of_mul_le_mul_left _ (exp_pos (δ - B))
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans
      (hbig.le.trans (hnb.trans_eq ?_))
    rw [← exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- A positive share of the high-density estimate suffices. No restriction
on the ratio of the clique orders is needed. -/
theorem Density.mix (hd : Density Γ p u v) (hs : Supported Γ a b)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ A)
    (hb : θ * v + (1 - θ) * b ≤ B) : Density Γ p A B := by
  intro L
  filter_upwards [hd (L / θ)] with C hC
  intro n G hf S k l hk hl he
  exact mix_exp (t := 0) hθ.le hθ' ha hb (hC G hf S k l hk hl he)
    (by simpa using hs C G hf S k l hk hl) (by simp [mul_div_cancel₀ _ hθ.ne'])

/-- Away from the diagonal, a single blue choice may suffice when red
density is low. -/
theorem Density.improves (hd : Density Γ p A B) (hmem : (A,B) ∈ Γ)
    (hp : exp (-B) < 1 - p) : Improves Γ A B := by
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), exp (δ - B) < 1 - p :=
    ((continuous_id'.sub continuous_const).rexp.continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using hp))
  filter_upwards [ht] with δ hδ
  filter_upwards [hd δ] with C hC
  intro n G hf S k l hk hl
  by_cases he : Dense G S p
  · rw [← add_sub_assoc]
    exact hC G hf S k l hk hl he
  · exact greedy ((hf _ hmem).1) hδ.le hk hl he

/-- Hypotheses verified for the finite collection of candidate lines. -/
structure ClosedFamily (Γ : Set (ℝ × ℝ)) : Prop where
  finite : Γ.Finite
  nonneg : ∀ x ∈ Γ, 0 ≤ x.1 ∧ 0 ≤ x.2
  improve : ∀ x ∈ Γ, Improves Γ x.1 x.2

private theorem fits_large (h : ClosedFamily Γ) {n : ℕ} (G : SimpleGraph (Fin n)) {C : ℝ}
    (hc : (n : ℝ) ≤ exp C) : Fits Γ G C := by
  intro x hx
  obtain ⟨ha, hb⟩ := h.nonneg _ hx
  have ht (H : SimpleGraph (Fin n)) : Plane H C x.1 x.2 := by
    intro S k l _ _
    have hs : (S.card : ℝ) ≤ n := by exact_mod_cast (card_finset_fin_le S)
    refine hs.trans (hc.trans (exp_le_exp.mpr ?_))
    exact le_add_of_nonneg_left (by positivity)
  exact ⟨ht _, ht _⟩

theorem ClosedFamily.uniform (h : ClosedFamily Γ) :
    ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C := by
  have hi := (eventually_all_finite h.finite).mpr h.improve
  obtain ⟨δ, hδ, ht⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and hi).exists
  obtain ⟨C₀, h₀⟩ := eventually_atTop.mp ((eventually_all_finite h.finite).mpr ht)
  filter_upwards [eventually_ge_atTop C₀] with C hC
  intro n G
  have drop (m : ℕ) : Fits Γ G (C + m * δ) → Fits Γ G C := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hfit
      apply ih
      have hm : C₀ ≤ C + (↑(m+1 : ℕ) : ℝ) * δ :=
        hC.trans (le_add_of_nonneg_right (by positivity))
      have he : C + (↑(m+1 : ℕ) : ℝ) * δ - δ = C + m * δ := by push_cast; ring
      intro x hx
      rw [← he]
      exact ⟨h₀ _ hm x hx G hfit, h₀ _ hm x hx Gᶜ hfit.swap⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) - C) / δ)
  apply drop m
  apply fits_large h G
  have he := (div_lt_iff₀ hδ).mp hm
  linarith [Real.add_one_le_exp (C + m * δ)]

end DiagonalRamseyImpl
