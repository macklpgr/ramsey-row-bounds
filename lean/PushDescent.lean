/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushTwinMoves

/-!
# Clique descent with two simultaneous neighbourhoods

The red step restricts the rows and the red columns. The blue step
restricts the rows and the blue columns. Deletion in either set of
columns is available at every stage.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {G : SimpleGraph ι} {X Y Z T U : Finset ι}
    {k m l n : ℕ} {u z L η ξ p q J K a b h h' : ℝ} {H : ℕ}

section
variable [DecidableEq ι]

/-- Two partially constructed cliques. The two sets of columns have
different targets in the colour opposite to their respective clique. -/
structure Arena (G : SimpleGraph ι) (X Y Z : Finset ι) (k m l n : ℕ) : Prop where
  red : Avoid G (X ∪ Y) k
  blue : Avoid Gᶜ (X ∪ Z) m
  onY : Avoid Gᶜ Y l
  onZ : Avoid G Z n

theorem Arena.shrink (g : Arena G X Y Z k m l n) (ht : T ⊆ Y) (hu : U ⊆ Z) :
    Arena G X T U k m l n :=
  ⟨g.red.mono (union_subset_union Subset.rfl ht), g.blue.mono (union_subset_union Subset.rfl hu),
    g.onY.mono ht, g.onZ.mono hu⟩

theorem Arena.left (g : Arena G X Y Z (k + 1) m l n) {v : ι} (hv : v ∈ X) :
    Arena G (nb G X v) (nb G Y v) Z k m l n := by
  refine ⟨?_, g.blue.mono (union_subset_union nb_sub Subset.rfl), g.onY.mono nb_sub, g.onZ⟩
  rw [← nb_union]
  exact g.red.step (mem_union_left _ hv)

theorem Arena.right (g : Arena G X Y Z k (m + 1) l n) {v : ι} (hv : v ∈ X) :
    Arena G (nb Gᶜ X v) Y (nb Gᶜ Z v) k m l n := by
  refine ⟨g.red.mono (union_subset_union nb_sub Subset.rfl), ?_, g.onY, g.onZ.mono nb_sub⟩
  rw [← nb_union]
  exact g.blue.step (mem_union_left _ hv)

end

/-- The only size losses are on the two column sets. -/
def cap (u z L η ξ : ℝ) (k m : ℕ) (Y Z : Finset ι) :=
  exp (u * k + z * m + L) * (Y.card : ℝ) ^ η * (Z.card : ℝ) ^ ξ

theorem cap_nn (u z L η ξ : ℝ) (k m : ℕ) (Y Z : Finset ι) : 0 ≤ cap u z L η ξ k m Y Z := by
  unfold cap
  positivity

private lemma cap_left (hη : 0 < η) (ht : T ⊆ Y) :
    cap u z L η ξ k m T Z ≤ cap u z L η ξ (k + 1) m Y Z * exp (-u) := by
  unfold cap
  rw [mul_right_comm _ ((Z.card : ℝ) ^ _) _, mul_right_comm _ ((Y.card : ℝ) ^ _) (exp _), ← exp_add,
    show u * ↑(k + 1) + z * m + L + -u = u * k + z * m + L by push_cast; ring]
  gcongr

private lemma cap_right (hξ : 0 < ξ) (hu : U ⊆ Z) :
    cap u z L η ξ k m Y U ≤ cap u z L η ξ k (m + 1) Y Z * exp (-z) := by
  unfold cap
  rw [mul_right_comm _ ((Z.card : ℝ) ^ _) _, mul_right_comm _ ((Y.card : ℝ) ^ _) (exp _), ← exp_add,
    show u * k + z * ↑(m + 1) + L + -z = u * k + z * m + L by push_cast; ring]
  gcongr

private lemma cap_first (hy : Y.Nonempty) (T : Finset ι) :
    cap u z L η ξ k m T Z =
      cap u z L η ξ k m Y Z * ((T.card : ℝ) ^ η / (Y.card : ℝ) ^ η) := by
  have hh : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hy
  have hp := Real.rpow_pos_of_pos hh η
  unfold cap
  field_simp

private lemma cap_second (hz : Z.Nonempty) (U : Finset ι) :
    cap u z L η ξ k m Y U =
      cap u z L η ξ k m Y Z * ((U.card : ℝ) ^ ξ / (Z.card : ℝ) ^ ξ) := by
  have hh : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr hz
  have hp := Real.rpow_pos_of_pos hh ξ
  unfold cap
  field_simp

/-- Zero is a placeholder for the weights quantified over in `Joint`. -/
def side (G : SimpleGraph ι) (p h : ℝ) (Y : Finset ι) : Layer ι h := ⟨G, p, Y, 0⟩

/-- A position must have positive orders and stay admissible under deletion
of columns and under either clique move. -/
structure Stable (G : SimpleGraph ι) (D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop) : Prop where
  pos : ∀ {X Y Z k m}, D X Y Z k m → 0 < k ∧ 0 < m
  shrink : ∀ {X Y Z k m T U}, D X Y Z k m → T ⊆ Y → U ⊆ Z → D X T U k m
  left : ∀ {X Y Z k m v}, D X Y Z (k + 1) m → v ∈ X → D (nb G X v) (nb G Y v) Z k m
  right : ∀ {X Y Z k m v}, D X Y Z k (m + 1) → v ∈ X → D (nb Gᶜ X v) Y (nb Gᶜ Z v) k m

theorem arena_stable [DecidableEq ι] (G : SimpleGraph ι) (l n : ℕ) :
    Stable G (fun X Y Z k m ↦ Arena G X Y Z k m l n) where
  pos g := ⟨g.red.pos, g.blue.pos⟩
  shrink := Arena.shrink
  left g h := g.left h
  right g h := g.right h

/-- All terminal and combinatorial information is supplied by the state
predicate. No lower bound on column sizes is required along the descent. -/
theorem descent {ω : Pair} {L₀ : ℝ} [Fintype ι] [DecidableEq ι] (ha : Ready H h J a p ω.light.red) (hb : Ready H h' K b q ω.light.blue)
    (ha₂ : Ready H h J a p ω.light.blue) (hb₂ : Ready H h' K b q ω.light.red)
    (ha₃ : Ready H h J a p ω.heavy.red) (hb₃ : Ready H h' K b q ω.heavy.blue)
    (ha₄ : Ready H h J a p ω.heavy.blue) (hb₄ : Ready H h' K b q ω.heavy.red)
    (hp : PairPrices ω L₀ p q J K u z) (he : 2 * a * J = η) (hf : 2 * b * K = ξ)
    (hη : 0 < η) (hξ : 0 < ξ)
    {D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop} (d : Stable G D)
    (terminal : ∀ (X Y Z : Finset ι) (k m : ℕ), D X Y Z k m →
      (Y.card : ℝ) ^ J * (Z.card : ℝ) ^ K ≤ cap u z L η ξ k m Y Z * (0.00001 * exp (-max u z)))
    (g : D X Y Z k m) :
    Sweep H X (side G p h Y) (side Gᶜ q h' Z) (cap u z L η ξ k m Y Z) := by
  generalize heq : k + m + Y.card + Z.card = N
  induction N using Nat.strong_induction_on generalizing k m X Y Z with
  | h N ih =>
    by_contra ht
    have hh : 0 < H := by exact_mod_cast ha.pos
    obtain ⟨hy, hz, δ, γ, α, β, hδ, hγ, hδ', hγ', o, la, lb, hfail⟩ :=
      failed_sweep hh ha.hpos hb.hpos (cap_nn ..) ha.lower hb.lower ht
    change Y.Nonempty at hy
    change Z.Nonempty at hz
    let A := ((side G p h Y).shift δ).weight α
    let B := ((side Gᶜ q h' Z).shift γ).weight β
    change Winner H X A B at o
    let W := (δ * γ) ^ H
    have hw : 0 < W := by unfold W; positivity
    have hw' : W ≤ 1 := pow_le_one₀ (by positivity)
      ((mul_le_mul_of_nonneg_right hδ' hγ.le).trans (by simpa using hγ'))
    change cap u z L η ξ k m Y Z / W < value H X A B at hfail
    have hfail' : cap u z L η ξ k m Y Z / W < value H X B A :=
      hfail.trans_eq (value_swap H X A B)
    have h₁ : Spread A.ν A.Y a := by
      apply o.spread ha he
      intro T hT
      change T ⊂ Y at hT
      have hcard := card_lt_card hT
      have hsmall := ih (k + m + T.card + Z.card) (by omega)
        (d.shrink g hT.1 Subset.rfl) rfl δ γ hδ hγ hδ' hγ'
      refine hsmall.mono ?_
      rw [cap_first hy, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail.le (by positivity)
    have h₂ : Spread B.ν B.Y b := by
      apply o.swap.spread hb hf
      intro U hU
      change U ⊂ Z at hU
      have hcard := card_lt_card hU
      have hsmall := ih (k + m + Y.card + U.card) (by omega)
        (d.shrink g Subset.rfl hU.1) rfl δ γ hδ hγ hδ' hγ'
      refine hsmall.swap.mono ?_
      rw [cap_second hz, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail'.le (by positivity)
    refine o.defeats ha hb ha₂ hb₂ ha₃ hb₃ ha₄ hb₄ (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_right hγ.le)
      hδ hγ la lb hp rfl h₁ h₂ ?_ ?_ ?_
    · rw [ha.match_pow, hb.match_pow]
      have hm := (le_div_self (cap_nn u z L η ξ k m Y Z) hw hw').trans hfail.le
      exact (terminal X Y Z k m g).trans (mul_le_mul_of_nonneg_right hm (by positivity))
    · intro v hv
      cases k with
      | zero => exact (Nat.not_lt_zero _ (d.pos g).1).elim
      | succ k =>
        have hc := card_le_card (nb_sub (G := G) (X := Y) (v := v))
        have hsmall := ih (k + m + (nb G Y v).card + Z.card) (by omega) (d.left g hv) rfl
        refine (hsmall δ γ hδ hγ hδ' hγ').mono ?_
        refine (div_le_div_of_nonneg_right (cap_left hη nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le
    · intro v hv
      cases m with
      | zero => exact (Nat.not_lt_zero _ (d.pos g).2).elim
      | succ m =>
        have hc := card_le_card (nb_sub (G := Gᶜ) (X := Z) (v := v))
        have hsmall := ih (k + m + Y.card + (nb Gᶜ Z v).card) (by omega) (d.right g hv) rfl
        refine (hsmall δ γ hδ hγ hδ' hγ').swap.mono ?_
        refine (div_le_div_of_nonneg_right (cap_right hξ nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le

end DiagonalRamseyImpl.Push
