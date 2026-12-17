/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Flex namespace permits partial tilts down to 0.13.
-/
module

public import FlexResponse

/-!
# Summing the two-colour response test

The lower bound from the Gram matrices is incompatible with both clique
moves and three unrestricted column tests. The polynomial uses
one fixed pair of scales for all active rows in the selected set.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Flex

open Finset Real Filter Topology


variable {ι : Type} {X S : Finset ι} {μ : ι → ℝ} {H : ℕ}

open scoped Classical

/-- An edge uses the full tilt in its own colour. -/
def orient (G : SimpleGraph ι) (v i : ι) (f g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if G.Adj v i then f x y else g y x

/-- Only the move on a blue edge is multiplied by the relative weight. -/
def moveTerm (ω : Plan) (G : SimpleGraph ι) (v i : ι) (H : ℕ) :=
  orient G v i (fun x y ↦ both H x (ω.blue * y))
    (fun x y ↦ ω.weight * both H x (ω.red * y))

private lemma main_sum (ω : Plan) (G : SimpleGraph ι) (H : ℕ) {v : ι} (hv : v ∈ S)
    (t u : ι → ℝ) (μ : ι → ℝ) :
    ∑ i ∈ S, μ i * moveTerm ω G v i H (t i) (u i) =
      ∑ i ∈ nb G S v, μ i * both H (t i) (ω.blue * u i) +
      ω.weight * (∑ i ∈ nb Gᶜ S v, μ i * both H (u i) (ω.red * t i)) +
      ω.weight * (μ v * both H (u v) (ω.red * t v)) := by
  rw [← sum_nb G hv, mul_sum]
  congr 1
  · congr 1
    · exact sum_congr rfl fun i hi ↦ by simp [moveTerm, orient, (mem_nb.mp hi).2]
    · exact sum_congr rfl fun i hi ↦ by
        have ha := (mem_nb.mp hi).2
        rw [SimpleGraph.compl_adj] at ha
        simp [moveTerm, orient, ha.2, mul_left_comm]
  · simp [moveTerm, orient, mul_left_comm]

private lemma orient_combine (ω : Plan) (G : SimpleGraph ι) (v i : ι) (H : ℕ) (x y : ℝ) :
    orient G v i (combine ω.blue 1 (both H)) (combine ω.red ω.weight (both H)) x y =
      moveTerm ω G v i H x y +
        1e-11 * (both H x (-0.19 * y) + both H (-0.19 * x) y) +
        1e-11 * both H (-0.19 * x) (-0.19 * y) := by
  unfold moveTerm orient
  split <;> unfold combine both <;> ring

/-- All tests that occur at one pivot. They have been restricted to the same
large subset at both ends of each edge. -/
structure Tests (ω : Plan) (L : ℝ) (G : SimpleGraph ι) (H : ℕ) (S : Finset ι) (μ : ι → ℝ)
    (v : ι) (t u : ι → ℝ) : Prop where
  moves : ∑ i ∈ nb G S v, μ i * both H (t i) (ω.blue * u i) +
      ω.weight * (∑ i ∈ nb Gᶜ S v, μ i * both H (u i) (ω.red * t i)) ≤ L
  atom : ω.weight * (μ v * both H (u v) (ω.red * t v)) ≤ 0.00001
  first : ∑ i ∈ S, μ i * both H (t i) (-0.19 * u i) ≤ 100000
  second : ∑ i ∈ S, μ i * both H (-0.19 * t i) (u i) ≤ 100000
  last : ∑ i ∈ S, μ i * both H (-0.19 * t i) (-0.19 * u i) ≤ 100000

private theorem Tests.strict {ω : Plan} {L : ℝ} {G : SimpleGraph ι} {t u : ι → ℝ}
    (h : 1e36 ≤ (H : ℝ)) {v : ι} (hv : v ∈ S)
    (hn : ∀ i, 0 ≤ μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    (ht : Tests ω L G H S μ v t u) {x y : ι → ℝ}
    {P : Profile} {z r : ℚ} (hp : P.Valid) (hq : (P.turn z r).Valid) (h₁ : (P.r : ℝ) = 1)
    (hb : (P.z : ℝ) = ω.blue) (ha : (z : ℝ) = ω.red) (hr : (r : ℝ) = ω.weight) (hl : L + 0.00002 ≤ P.C)
    (hx : ∀ i ∈ S, |t i - x i| ≤ 1e-9 * |x i|) (hy : ∀ i ∈ S, |u i - y i| ≤ 1e-9 * |y i|) :
    ∑ i ∈ S, μ i * P.poly (x i) (y i) < 0 := by
  have he : (∑ i ∈ S, μ i) * (P.C : ℝ) + (∑ i ∈ S, μ i * P.poly (x i) (y i)) ≤
      ∑ i ∈ S, μ i * moveTerm ω G v i H (t i) (u i) +
      1e-11 * (∑ i ∈ S, μ i * both H (t i) (-0.19 * u i) +
        ∑ i ∈ S, μ i * both H (-0.19 * t i) (u i)) +
      1e-11 * ∑ i ∈ S, μ i * both H (-0.19 * t i) (-0.19 * u i) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    have hp : (P.C : ℝ) + P.poly (x i) (y i) ≤
        orient G v i (combine ω.blue 1 (both H)) (combine ω.red ω.weight (both H)) (t i) (u i) := by
      rw [← hb, ← ha, ← hr]
      unfold orient
      split
      · rw [← h₁]
        exact response_bound hp h (hx i hi) (hy i hi)
      rw [P.poly_swap z r]
      exact response_bound hq h (hy i hi) (hx i hi)
    rw [orient_combine] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (hn i)]
  rw [main_sum ω G H hv] at he
  linarith only [he, mul_le_mul_of_nonneg_right hs hp.clo, hl, hp.chi, ht.moves, ht.atom,
    ht.first, ht.second, ht.last]

/-- At least one row of two scaled Gram matrices must violate the tests. -/
theorem tests_impossible {ω : Plan} {L : ℝ} (hz : Admissible ω L)
    {G : SimpleGraph ι} {R B : ι → ι → ℝ} {r s : ι → ℝ}
    (h : 1e36 ≤ (H : ℝ)) (hR : Kernel S R) (hB : Kernel S B)
    (hn : ∀ i, 0 ≤ μ i) (hp : ∀ i ∈ S, 0 < μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ i ∈ S, |r i - a| ≤ 1e-9 * a) (hu : ∀ i ∈ S, |s i - b| ≤ 1e-9 * b)
    (ht : ∀ v ∈ S, Tests ω L G H S μ v (fun i ↦ R v i * r i) (fun i ↦ B v i * s i)) :
    False := by
  have hne : S.Nonempty := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ S, μ i) ≠ 0 by linarith)
    exact ⟨i, hi⟩
  obtain ⟨P,z,w,hP,hQ,h₁,hb₀,ha₀,hr₀,hl⟩ := hz
  have hc := P.poly_mean hP.alo hP.blo hP.wlo hP.alo' hP.dlo (hR.scale ha.le) (hB.scale hb.le) μ
  have he {t c : ℝ} (hc : 0 < c) (hd : |t - c| ≤ 1e-9 * c) (u : ℝ) :
      |u * t - u * c| ≤ 1e-9 * |u * c| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hc, mul_left_comm (1e-9 : ℝ)]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  apply not_lt_of_ge hc
  refine sum_neg ?_ hne
  intro v hv
  exact mul_neg_of_pos_of_neg (hp v hv) ((ht v hv).strict h hv hn hs hP hQ h₁ hb₀ ha₀ hr₀ hl
    (fun i hi ↦ he ha (hr i hi) _) (fun i hi ↦ he hb (hu i hi) _))

/-- Small excess over the tangent forces a small first absolute moment. -/
theorem center_small (h : 2 ≤ (H : ℝ)) (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {t : ι → ℝ} (ht : 0 ≤ ∑ i ∈ X, μ i * t i)
    (ht' : ∑ i ∈ X, μ i * response H (t i) ≤ 1 + 1e-36) :
    ∑ i ∈ X, μ i * |t i| ≤ 4e-18 := by
  have hp (x : ℝ) : |x| ≤ 2e-18 - x + 2e18 * (response H x - 1 - x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith only [response_sq h hx, sq_nonneg (x - 2e-18)]
    rw [abs_of_nonpos hx]
    linarith only [response_tangent (H := H) (by linarith) x]
  have hb : ∑ i ∈ X, μ i * |t i| ≤ (∑ i ∈ X, μ i) * 2e-18 - (∑ i ∈ X, μ i * t i) +
      2e18 * ((∑ i ∈ X, μ i * response H (t i)) - ∑ i ∈ X, μ i - ∑ i ∈ X, μ i * t i) := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (hp (t i)) (hn i)]
  linarith only [hb, hw, ht, ht']

/-- Keep only active rows where both column corrections are small. -/
theorem good_subset (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {t u : ι → ℝ} (ht : ∑ i ∈ X, μ i * |t i| ≤ 5e-18)
    (hu : ∑ i ∈ X, μ i * |u i| ≤ 5e-18) :
    ∃ S ⊆ X, 0.9999999999 ≤ ∑ i ∈ S, μ i ∧
      ∀ i ∈ S, 0 < μ i ∧ |t i| ≤ 0.000001 ∧ |u i| ≤ 0.000001 := by
  classical
  let S := X.filter fun i ↦ 0 < μ i ∧ |t i| ≤ 0.000001 ∧ |u i| ≤ 0.000001
  refine ⟨S, filter_subset _ _, ?_, fun _ hi ↦ (mem_filter.mp hi).2⟩
  have hh : (∑ i ∈ X, μ i) * 0.000001 ≤ (∑ i ∈ S, μ i) * 0.000001 +
      (∑ i ∈ X, μ i * |t i|) + ∑ i ∈ X, μ i * |u i| := by
    unfold S
    rw [sum_mul, sum_mul, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have h₁ := mul_nonneg (hn i) (abs_nonneg (t i))
    have h₂ := mul_nonneg (hn i) (abs_nonneg (u i))
    split
    · linarith only [h₁, h₂]
    next hm =>
      rcases (hn i).eq_or_lt with he | hp
      · simp [← he]
      by_cases ha : |t i| ≤ 0.000001
      · have hb : 0.000001 < |u i| := lt_of_not_ge fun hb ↦ hm ⟨hp, ha, hb⟩
        linarith only [h₁, mul_lt_mul_of_pos_left hb hp]
      linarith only [h₂, mul_lt_mul_of_pos_left (lt_of_not_ge ha) hp]
  linarith only [hh, ht, hu, hw]


end DiagonalRamseyImpl.Flex
