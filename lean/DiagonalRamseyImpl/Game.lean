module

public import DiagonalRamseyImpl.Moves

/-!
# The two-set induction

The red target is common to the two sets. The blue targets are separate.
Besides the two changes of clique order, deletion of columns is available
without changing either target.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset

variable {ι : Type} [DecidableEq ι] {G : SimpleGraph ι} {X Y S T : Finset ι}
  {k m l : ℕ} {a b c D p d j e w Q : ℝ}

/-- The current forbidden cliques. -/
structure Game (G : SimpleGraph ι) (X Y : Finset ι) (k m l : ℕ) : Prop where
  red : Avoid G (X ∪ Y) k
  blueX : Avoid Gᶜ X m
  blueY : Avoid Gᶜ Y l

theorem Game.restrict (h : Game G X Y k m l) (hS : S ⊆ X) (hT : T ⊆ Y) :
    Game G S T k m l :=
  ⟨h.red.mono (union_subset_union hS hT), h.blueX.mono hS, h.blueY.mono hT⟩

theorem Game.redMove (h : Game G X Y (k + 1) m l) {v : ι} (hv : v ∈ X) :
    Game G (nb G X v) (nb G Y v) k m l := by
  refine ⟨?_, h.blueX.mono nb_sub, h.blueY.mono nb_sub⟩
  rw [← nb_union]
  exact h.red.step (mem_union_left _ hv)

theorem Game.blueMove (h : Game G X Y k (m + 1) l) {v : ι} (hv : v ∈ X) :
    Game G (nb Gᶜ X v) Y k m l :=
  ⟨(h.restrict nb_sub Subset.rfl).red, h.blueX.step hv, h.blueY⟩

/-- An affine potential in the remaining clique orders. -/
def budget (a b c D : ℝ) (k m l : ℕ) : ℝ := a * k + b * m + c * l + D

/-- The factor on the right of the homogeneous estimate. -/
def allowance (e j a b c D : ℝ) (k m l : ℕ) (Y : Finset ι) : ℝ :=
  exp (e * budget a b c D k m l) * (Y.card : ℝ) ^ (e * (j - 1))

omit [DecidableEq ι] in
theorem allowance_pos (e j a b c D : ℝ) (k m l : ℕ) (hY : Y.Nonempty) :
    0 < allowance e j a b c D k m l Y := by
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  exact mul_pos (exp_pos _) (Real.rpow_pos_of_pos hy _)

/-- It suffices to find a suitable pivot whenever an optimum would violate
the proposed bound. -/
def Pivots (G : SimpleGraph ι) (d j e w a b c D Q : ℝ) : Prop :=
  ∀ (X Y : Finset ι) (k m l : ℕ) (μ ν : ι → ℝ), Game G X Y k m l →
    Optimum G d (1 - e * w) (1 - e * j) μ ν X Y →
    allowance e j a b c D k m l Y < score G d (1 - e * w) (1 - e * j) μ ν X Y →
    ∃ v ∈ X, 0 < μ v ∧ Q ≤ ∑ i ∈ nb Gᶜ X v, μ i

theorem zero_pivots (G : SimpleGraph ι) (d j e w a b c D : ℝ) :
    Pivots G d j e w a b c D 0 := by
  intro X Y k m l μ ν _ o _
  obtain ⟨v, hv, hμ⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne o.rows one_ne_zero)
  exact ⟨v, hv, (o.row_nn v).lt_of_ne (Ne.symm hμ), sum_nonneg fun i _ ↦ o.row_nn i⟩

omit [DecidableEq ι] in
private theorem after_red (ht : 0 < e * (j - 1)) (hT : T ⊆ Y) :
    allowance e j a b c D k m l T ≤
    allowance e j a b c D (k + 1) m l Y * exp (-e * a) := by
  unfold allowance
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  have he : e * budget a b c D (k + 1) m l + -e * a = e * budget a b c D k m l := by
    simp only [budget, Nat.cast_add, Nat.cast_one]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast card_le_card hT) ht.le) (exp_pos _).le

omit [DecidableEq ι] in
private theorem after_blue :
    allowance e j a b c D k m l Y =
    allowance e j a b c D k (m + 1) l Y * exp (-e * b) := by
  unfold allowance
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  congr 2
  simp only [budget, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform two-set estimate at a single weight. The terminal comparison with
the column count is required for every state, even in the middle of a play. -/
theorem Local.run (hl : Local p j e w a b Q) (hp : 0 < p) (hd : 0 < d)
    (hs : 0 < 1 - e * w) (hh : 0 < 1 - e * j) (hh' : 1 - e * j < 1)
    (ht : 0 < e * (j - 1)) (win : Window p d (1 - e * j) (e * (j - 1))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (c D : ℝ),
        (∀ (X Y : Finset ι) (k m l : ℕ), Game G X Y k m l →
          (Y.card : ℝ) ^ (1 - (1 - e * j)) ≤ allowance e j a b c D k m l Y * δ) →
        Pivots G d j e w a b c D Q →
        ∀ (X Y : Finset ι) (k m l : ℕ), Game G X Y k m l →
          MatrixBound G d (1 - e * w) (1 - e * j) X Y (allowance e j a b c D k m l Y) := by
  obtain ⟨δ, hδ, step⟩ := hl.restrictions hp hd hs hh hh' ht win
  refine ⟨δ, hδ, ?_⟩
  intro ι _ _ G c D terminal pivot X Y k m l g
  generalize he : k + m + Y.card = N
  induction N using Nat.strong_induction_on generalizing k m X Y with
  | h N ih =>
    by_contra hf
    obtain ⟨_, hy, μ, ν, o, hfail⟩ := failed_bound hs hh
      (show 0 ≤ allowance e j a b c D k m l Y from
        mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by positivity) _)) hf
    have hpos := (allowance_pos _ _ _ _ _ _ _ _ _ hy).trans hfail
    have spread : Diffuse ν Y (1 - e * j) (e * (j - 1)) := by
      refine o.diffuse hh (exp_pos (e * budget a b c D k m l)) hfail.le ?_
      intro T hT
      have hcard := card_lt_card hT
      exact ih (k + m + T.card) (by omega) X T k m (g.restrict Subset.rfl hT.1) rfl
    obtain ⟨v, hv, hm, hQ⟩ := pivot X Y k m l μ ν g o hfail
    have small := step G X Y μ ν v o hy hpos spread hv hm hQ
    apply (not_lt_of_ge (terminal X Y k m l g))
    refine (mul_lt_mul_of_pos_right hfail hδ).trans_le (small ?_ ?_)
    · cases k with
      | zero => exact (Nat.not_lt_zero _ g.red.pos).elim
      | succ k =>
        have hc := card_le_card (nb_sub (G := G) (X := Y) (v := v))
        have red := ih (k + m + (nb G Y v).card) (by omega) _ _ _ _ (g.redMove hv) rfl
        exact red.mono ((after_red ht nb_sub).trans
          (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))
    · cases m with
      | zero => exact (Nat.not_lt_zero _ g.blueX.pos).elim
      | succ m =>
        have blue := ih (k + m + Y.card) (by omega) _ _ _ _ (g.blueMove hv) rfl
        exact blue.mono (after_blue.le.trans
          (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))

end DiagonalRamseyImpl
