module

public import DiagonalRamseyImpl.Weights

/-!
# Passing back to ordinary edge density

Use the same vertex set on both sides of the incidence matrix and test the
homogeneous bound with unit weights. The missing diagonal costs one linear
term, absorbed once the set is large enough.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

variable {Γ : Set (ℝ × ℝ)} {p r e w a b c u v : ℝ}

private theorem unit_lower {ι : Type} {G : SimpleGraph ι} {S : Finset ι}
    (hd : Dense G S p) (hr : 0 < r) (hc : 4 / r ≤ (S.card : ℝ)) (s h : ℝ) :
    r / 4 * (S.card : ℝ) ^ 2 ≤ score G (p - r / 2) s h (fun _ ↦ 1) (fun _ ↦ 1) S S := by
  have he : score G (p - r / 2) s h (fun _ ↦ 1) (fun _ ↦ 1) S S =
      edges G S - (S.card : ℝ) ^ 2 * (p - r / 2) := by
    simp [score, edges, sum_sub_distrib, sq, mul_assoc, mul_sub]
  rw [he]
  unfold Dense at hd
  linarith only [hd, edges_add G S,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hc) (Nat.cast_nonneg (α := ℝ) S.card)]

private theorem projection_arith {N L C : ℝ} {k l : ℕ} (hr : 0 < r) (he : 0 < e)
    (hw : 0 < w) (hN : 0 < N) (ha : a ≤ (1 + w) * u) (hb : b + c ≤ (1 + w) * v)
    (h : r / 4 * N ^ 2 ≤
      exp (e * budget a b c ((1 + w) * C - ((1 + w) * L - log (r / 4) / e)) k l l) *
        N ^ (e * (1 + r - 1)) * N ^ (1 - e * w) * N ^ (1 - e * (1 + r))) :
    N ≤ exp (u * k + v * l + C - L) := by
  have ht := log_le_log (show 0 < r / 4 * N ^ 2 by positivity) h
  simp only [log_mul (by positivity : r / 4 ≠ 0) (by positivity : N ^ 2 ≠ 0),
    log_pow, Nat.cast_ofNat] at ht
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_rpow hN, log_rpow hN, log_rpow hN] at ht
  unfold budget at ht
  apply (log_le_iff_le_exp hN).mp
  apply le_of_mul_le_mul_left _ (show 0 < e * (1 + w) by positivity)
  have heq : e * (log (r / 4) / e) = log (r / 4) := by field_simp
  linarith only [ht, heq,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)) he.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg l)) he.le]

theorem Weighted.project (h : Weighted Γ p w a b c) (hw : 0 < w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ (1 + w) * u) (hb : b + c ≤ (1 + w) * v) :
    Density Γ p u v := by
  obtain ⟨r, hr, h₁⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and h).exists
  obtain ⟨e, he, h₂⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and h₁).exists
  intro L
  filter_upwards [h₂ ((1 + w) * L - log (r / 4) / e),
    eventually_ge_atTop (log (4 / r) + L)] with C hC hlarge
  intro n G hf S k l hk hl hd
  have hr' : 0 < 4 / r := by positivity
  rcases le_total (S.card : ℝ) (4 / r) with hsmall | hc
  · refine hsmall.trans ((log_le_iff_le_exp hr').mp ?_)
    linarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg hv (Nat.cast_nonneg (α := ℝ) l)]
  have g : Game G S S k l l := ⟨by simpa using hk, hl, hl⟩
  have ht := hC G hf S S k l l g (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one)
  have hcard : (∑ _ ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  rw [hcard] at ht
  exact projection_arith hr he hw (hr'.trans_le hc) ha hb ((unit_lower hd hr hc _ _).trans ht)

end DiagonalRamseyImpl
