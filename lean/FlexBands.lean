/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Flex namespace permits partial tilts down to 0.13.
-/
module

public import FlexDescent

/-!
# Estimating degree bands in an induced subgraph

Use the joint bound on a positive proportion of the vertices. Finitely
many overlapping bands suffice. At each split one child retains at
least half of the rows.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Flex

open Finset Real Filter Topology


variable {Γ : Set (ℝ × ℝ)} {p q r t U V : ℝ} {ι : Type} {G : SimpleGraph ι}
    {X S : Finset ι} {k m : ℕ}

/-- A degree condition on a subset of the vertices of `S`. -/
def Degrees (G : SimpleGraph ι) (X S : Finset ι) (p : ℝ) : Prop :=
  ∀ i ∈ X, p * S.card ≤ ((nb G S i).card : ℝ)

theorem Degrees.mono (h : Degrees G X S p) {T : Finset ι} (ht : T ⊆ X) :
    Degrees G T S p := fun i hi ↦ h i (ht hi)

/-- A fixed saving `L` in the common additive constant when a positive fraction
of the vertices fall in a given degree range. -/
def Band (Γ : Set (ℝ × ℝ)) (p q U V : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
    ∀ (X S : Finset (Fin n)) (k m : ℕ), Avoid G S k → Avoid Gᶜ S m → X ⊆ S →
      ε * S.card ≤ X.card → Degrees G X S p → Degrees Gᶜ X S q →
        (S.card : ℝ) ≤ exp (U * k + V * m + (C - L))

/-- An estimate on a degree interval can be mixed with any global line.
The saving can be arbitrarily large, so any positive share suffices. -/
theorem Band.mix {a b θ u v : ℝ} (hd : Band Γ p q u v) (hs : Supported Γ a b)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ U)
    (hb : θ * v + (1 - θ) * b ≤ V) : Band Γ p q U V := by
  intro ε he L
  filter_upwards [hd ε he (L / θ)] with C hC
  intro n G hf X S k m hk hm hx hX h hp
  rw [← add_sub_assoc]
  have hc := hC G hf X S k m hk hm hx hX h hp
  rw [← add_sub_assoc] at hc
  exact mix_exp (t := 0) hθ.le hθ' ha hb hc
    (by simpa using hs C G hf S k m hk hm) (by simp [mul_div_cancel₀ _ hθ.ne'])

theorem degree_pair (G : SimpleGraph ι) {i : ι} (hi : i ∈ S) :
    ((nb G S i).card : ℝ) + (nb Gᶜ S i).card + 1 = S.card := by
  simpa using sum_nb G hi (fun _ ↦ (1 : ℝ))

private theorem split_degrees {ε : ℝ} (hs : X ⊆ S) (hx : ε * S.card ≤ X.card)
    (hN : 1 ≤ (1 - r - t) * (S.card : ℝ)) :
    (∃ T ⊆ X, ε / 2 * S.card ≤ T.card ∧ Degrees G T S r) ∨
    (∃ T ⊆ X, ε / 2 * S.card ≤ T.card ∧ Degrees Gᶜ T S t) := by
  classical
  let T := X.filter fun i ↦ r * S.card ≤ ((nb G S i).card : ℝ)
  have ht : T ⊆ X := filter_subset _ _
  rcases le_total (ε / 2 * S.card) T.card with h | h
  · exact Or.inl ⟨T, ht, h, fun i hi ↦ (mem_filter.mp hi).2⟩
  right
  refine ⟨X \ T, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht)]
    linarith
  intro i hi
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
  have ha : ((nb G S i).card : ℝ) < r * S.card :=
    lt_of_not_ge fun ha ↦ hn (mem_filter.mpr ⟨hi, ha⟩)
  linarith only [hN, ha, degree_pair G (hs hi)]

/-- Divide at an intermediate red degree. The strict overlap absorbs the diagonal. -/
theorem Band.join (ha : Band Γ r q U V) (hb : Band Γ p t U V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hrt : r + t < 1) : Band Γ p q U V := by
  intro ε he L
  have he' : 0 < ε / 2 := by positivity
  filter_upwards [ha _ he' L, hb _ he' L, eventually_ge_atTop (1 / (1 - r - t) + L)] with C h₁ h₂ hC
  intro n G hf X S k m hk hm hs hx hp hq
  rcases le_total (S.card : ℝ) (1 / (1 - r - t)) with h | h
  · refine (h.trans (le_sub_iff_add_le.mpr hC)).trans ?_
    have hn : 0 ≤ U * k + V * m := by positivity
    linarith only [hn, add_one_le_exp (U * k + V * m + (C - L))]
  have hn := (div_le_iff₀ (by linarith : 0 < 1 - r - t)).mp h
  rw [mul_comm] at hn
  rcases split_degrees (G := G) hs hx hn with ⟨T, ht, hc, hr⟩ | ⟨T, ht, hc, ht'⟩
  · exact h₁ G hf T S k m hk hm (ht.trans hs) hc hr (hq.mono ht)
  · exact h₂ G hf T S k m hk hm (ht.trans hs) hc (hp.mono ht) ht'


private theorem force_degree {C : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ht : exp (-V) < 1 - p) (hC : 1 / (1 - p - exp (-V)) ≤ C)
    (hN : exp (U * k + V * m + C) < (S.card : ℝ))
    (hstep : ∀ i ∈ S, ((nb Gᶜ S i).card : ℝ) ≤ exp (U * k + V * m + C - V)) :
    Degrees G S S p := by
  have hn : C < (S.card : ℝ) := by
    have hh := add_one_le_exp (U * k + V * m + C)
    have h : 0 ≤ U * k + V * m := by positivity
    linarith
  have hm := (div_le_iff₀ (sub_pos.mpr ht)).mp (hC.trans hn.le)
  intro i hi
  have hl := hstep i hi
  rw [sub_eq_add_neg, exp_add] at hl
  linarith only [hm, hl, mul_le_mul_of_nonneg_right hN.le (exp_pos (-V)).le, degree_pair G hi]

/-- Outside the middle range one neighbourhood step suffices. -/
theorem Band.improves (h : Band Γ p q U V) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hr : exp (-U) < 1 - q) (ht : exp (-V) < 1 - p) :
    Improves Γ U V := by
  filter_upwards with L
  filter_upwards [h 1 one_pos L, eventually_ge_atTop (1 / (1 - p - exp (-V)) + L),
    eventually_ge_atTop (1 / (1 - q - exp (-U)) + L)] with C hC hp hq
  intro n G hf S k m hk hm
  generalize he : k + m = N
  induction N using Nat.strong_induction_on generalizing k m S with
  | h N ih =>
    by_contra! hn
    have ha : Degrees G S S p := by
      refine force_degree hu hv ht (le_sub_iff_add_le.mpr hp) hn ?_
      intro i hi
      cases m with
      | zero => exact (Nat.not_lt_zero _ hm.pos).elim
      | succ m =>
        rw [show U * k + V * ↑(m + 1) + (C - L) - V = U * k + V * m + (C - L) by push_cast; ring]
        exact ih (k + m) (by omega) _ _ _ (hk.mono nb_sub) (hm.step hi) rfl
    have hb : Degrees Gᶜ S S q := by
      rw [add_comm (U * k)] at hn
      refine force_degree hv hu hr (le_sub_iff_add_le.mpr hq) hn ?_
      intro i hi
      cases k with
      | zero => exact (Nat.not_lt_zero _ hk.pos).elim
      | succ k =>
        rw [compl_compl, show V * m + U * ↑(k + 1) + (C - L) - U = U * k + V * m + (C - L) by push_cast; ring]
        exact ih (k + m) (by omega) _ _ _ (hk.step hi) (hm.mono nb_sub) rfl
    exact (hC G hf S S k m hk hm Subset.rfl (by simp) ha hb).not_gt hn

/-- A diagonal line of a closed family yields the desired bound after rounding. -/
theorem finish (h : ClosedFamily Γ) (hs : Supported Γ U U) (hu : 0 ≤ U)
    {B : ℝ} (hB : 0 < B) (hr : U + U < log B) : EventualUpper B := by
  obtain ⟨C, hC, hfit⟩ := ((eventually_ge_atTop (0 : ℝ)).and h.uniform).exists
  have hgap := sub_pos.mpr hr
  obtain ⟨K, hK⟩ := exists_nat_gt ((C + log 2) / (log B - (U + U)))
  refine ⟨K, ?_⟩
  intro k n hk hn G
  by_contra! he
  have h₁ : Avoid G univ k := fun S _ ↦ (he S).1
  have h₂ : Avoid Gᶜ univ k := fun S _ ↦ (he S).2
  have ht' : (n : ℝ) ≤ exp (U * k + U * k + C) := by simpa using hs C G (hfit G) _ _ _ h₁ h₂
  have hu' : 1 ≤ exp (U * k + U * k + C) := Real.one_le_exp_iff.mpr (by positivity)
  have hk' : (C + log 2) / (log B - (U + U)) < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
  have hpow : 2 * exp (U * k + U * k + C) ≤ B ^ k := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hB, exp_le_exp]
    linarith only [(div_lt_iff₀ hgap).mp hk']
  linarith


end DiagonalRamseyImpl.Flex
