/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushResponse
public import PushMixed

/-!
# Summing the two-colour response test

The lower bound from the Gram matrices is incompatible with both clique
moves and three unrestricted column tests. The polynomial uses
one fixed pair of scales for all active rows in the selected set.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


variable {ι : Type} {X S : Finset ι} {μ : ι → ℝ} {H : ℕ}

open scoped Classical
set_option maxHeartbeats 3000000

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

private theorem Tests.strict {cost : ℝ} {ω : Plan} {L : ℝ} {G : SimpleGraph ι} {t u : ι → ℝ}
    (h : 1e36 ≤ (H : ℝ)) {v : ι} (hv : v ∈ S)
    (hn : ∀ i, 0 ≤ μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    (ht : Tests ω L G H S μ v t u) {x y : ι → ℝ}
    {P : Profile} {z r : ℚ} (hp : P.Valid) (hq : (P.turn z r).Valid) (h₁ : (P.r : ℝ) = 1)
    (hb : (P.z : ℝ) = ω.blue) (ha : (z : ℝ) = ω.red) (hr : (r : ℝ) = ω.weight) (hl : L + (cost + 0.000015) ≤ P.C)
    (hx : ∀ i ∈ S, |t i - x i| ≤ 1e-9 * |x i|) (hy : ∀ i ∈ S, |u i - y i| ≤ 1e-9 * |y i|) :
    ∑ i ∈ S, μ i * P.poly (x i) (y i) < -cost := by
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
theorem tests_impossible {ω : Pair} {L : ℝ} (hz : Shared ω L)
    {G : SimpleGraph ι} {R B : ι → ι → ℝ} {r s : ι → ℝ}
    (h : 1e36 ≤ (H : ℝ)) (hR : Kernel S R) (hB : Kernel S B)
    (hn : ∀ i, 0 ≤ μ i) (hp : ∀ i ∈ S, 0 < μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ i ∈ S, |r i - a| ≤ 1e-9 * a) (hu : ∀ i ∈ S, |s i - b| ≤ 1e-9 * b)
    (hR' : ∀ i j, R i j = R j i) (hB' : ∀ i j, B i j = B j i)
    (hm : ∑ i ∈ S, μ i ≤ 1)
    (ht : ∀ v ∈ S, Tests ω.light L G H S μ v (fun i ↦ R v i * r i) (fun i ↦ B v i * s i) ∧
      Tests ω.light L Gᶜ H S μ v (fun i ↦ B v i * s i) (fun i ↦ R v i * r i))
    (ht₂ : ∀ v ∈ S, Tests ω.heavy ω.margin G H S μ v (fun i ↦ R v i * r i) (fun i ↦ B v i * s i) ∧
      Tests ω.heavy ω.margin Gᶜ H S μ v (fun i ↦ B v i * s i) (fun i ↦ R v i * r i)) :
    False := by
  have hne : S.Nonempty := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ S, μ i) ≠ 0 by linarith)
    exact ⟨i, hi⟩
  obtain ⟨P,z,w,W,z',w',hP,hQ,h₁,hb₀,ha₀,hr₀,hl,ha₁,hT,hc₁,
    gP,gQ,g₁,gb₀,ga₀,gr₀,gl,ga₁,gT,eqA,eqB,eqW,eqD⟩ := hz
  let X := fun v i ↦ R v i * a
  let Y := fun v i ↦ B v i * b
  let X₂ := fun v i ↦ (X v i)^2
  let Y₂ := fun v i ↦ (Y v i)^2
  have hx : Kernel S X := hR.scale ha.le
  have hy : Kernel S Y := hB.scale hb.le
  have hx2 : ∀ i j, X₂ i j = X₂ j i := by intro i j; unfold X₂ X; rw [hR']
  have hy2 : ∀ i j, Y₂ i j = Y₂ j i := by intro i j; unfold Y₂ Y; rw [hB']
  have hc := (P.rest hP.alo hP.blo hP.wlo hP.dlo ha₁ hc₁ hx hy).positive μ
  rw [← quad_expand] at hc
  have hf := product_floor hx2 hy2 (hx.pow 2) (hy.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ sq_nonneg _) hn hm
  let Q := fun v i ↦ P.basePoly (X v i) (Y v i) + 0.0072 * X v i * Y v i
  have he {t c : ℝ} (hc : 0 < c) (hd : |t - c| ≤ 1e-9 * c) (u : ℝ) :
      |u * t - u * c| ≤ 1e-9 * |u * c| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hc, mul_left_comm (1e-9 : ℝ)]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have light (v : ι) (hv : v ∈ S) :
      row S μ Q v - 0.0036 * (row S μ X₂ v + row S μ Y₂ v) +
        0.0018 * |row S μ X₂ v - row S μ Y₂ v| ≤ -0.000793 := by
    have h₁' : ∑ i ∈ S, μ i * P.poly (X v i) (Y v i) < -0.000793 :=
      (ht v hv).1.strict h hv hn hs hP hQ h₁ hb₀ ha₀ hr₀ (by linarith only [hl])
        (fun i hi ↦ he ha (hr i hi) _) (fun i hi ↦ he hb (hu i hi) _)
    have h₂' : ∑ i ∈ S, μ i * P.poly (Y v i) (X v i) < -0.000793 :=
      (ht v hv).2.strict h hv hn hs hP hQ h₁ hb₀ ha₀ hr₀ (by linarith only [hl])
        (fun i hi ↦ he hb (hu i hi) _) (fun i hi ↦ he ha (hr i hi) _)
    rcases le_total (row S μ X₂ v) (row S μ Y₂ v) with hd | hd
    · rw [abs_of_nonpos (sub_nonpos.mpr hd), neg_sub]
      refine le_trans (le_of_eq ?_) h₁'.le
      unfold row ev
      simp only [mul_add,mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold Q X₂ Y₂ Profile.poly
      rw [hT]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      refine le_trans (le_of_eq ?_) h₂'.le
      unfold row ev
      simp only [mul_add,mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold Q X₂ Y₂ Profile.poly Profile.basePoly
      rw [hT,ha₁,add_comm (Y v i) (X v i)]
      ring
  have heavy (v : ι) (hv : v ∈ S) :
      row S μ Q v - 0.0036 * (row S μ X₂ v + row S μ Y₂ v) +
        0.0072 * |row S μ X₂ v - row S μ Y₂ v| ≤ -(-0.000395) := by
    have h₁' : ∑ i ∈ S, μ i * W.poly (X v i) (Y v i) < -(-0.000395) :=
      (ht₂ v hv).1.strict (cost := -0.000395) h hv hn hs gP gQ g₁ gb₀ ga₀ gr₀ (by linarith only [gl])
        (fun i hi ↦ he ha (hr i hi) _) (fun i hi ↦ he hb (hu i hi) _)
    have h₂' : ∑ i ∈ S, μ i * W.poly (Y v i) (X v i) < -(-0.000395) :=
      (ht₂ v hv).2.strict (cost := -0.000395) h hv hn hs gP gQ g₁ gb₀ ga₀ gr₀ (by linarith only [gl])
        (fun i hi ↦ he hb (hu i hi) _) (fun i hi ↦ he ha (hr i hi) _)
    rcases le_total (row S μ X₂ v) (row S μ Y₂ v) with hd | hd
    · rw [abs_of_nonpos (sub_nonpos.mpr hd), neg_sub]
      refine le_trans (le_of_eq ?_) h₁'.le
      unfold row ev
      simp only [mul_add,mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold Q X₂ Y₂ Profile.poly Profile.basePoly Profile.factor
      rw [gT,ha₁,ga₁,eqA,eqB,eqW,eqD]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      refine le_trans (le_of_eq ?_) h₂'.le
      unfold row ev
      simp only [mul_add,mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold Q X₂ Y₂ Profile.poly Profile.basePoly Profile.factor
      rw [gT,ha₁,ga₁,eqA,eqB,eqW,eqD,add_comm (Y v i) (X v i)]
      ring
  have hstep (v : ι) (hv : v ∈ S) :
      row S μ Q v - 0.0036 * (row S μ X₂ v + row S μ Y₂ v) +
        0.0072 * gap (row S μ X₂ v) (row S μ Y₂ v) ≤ -0.000793 := by
    unfold gap
    rcases le_total (|row S μ X₂ v - row S μ Y₂ v|/4) (|row S μ X₂ v - row S μ Y₂ v| - 0.165) with h|h
    · rw [max_eq_right h]
      linarith only [heavy v hv]
    · rw [max_eq_left h]
      linarith only [light v hv]
  have htot : quad S μ μ Q - 0.0036 * (quad S μ μ X₂ + quad S μ μ Y₂) +
    0.0072 * ev S μ (fun v ↦ gap (row S μ X₂ v) (row S μ Y₂ v)) ≤ -0.000793 * ∑ i ∈ S, μ i := by
    unfold quad ev
    simp only [mul_add,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (hstep i hi) (hn i)]
  have hrest : (9/550) * quad S μ μ (fun i j ↦ X₂ i j * Y₂ i j) ≤ quad S μ μ Q := by
    apply sub_nonneg.mp
    refine hc.trans_eq ?_
    simp only [quad_expand,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ ?_
    unfold X₂ Y₂ Q
    ring
  linarith only [hf,hrest,htot,hs]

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


end DiagonalRamseyImpl.Push
