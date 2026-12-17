/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushThreshold

/-!
# The two clique moves and three unrestricted tests

A weighted sum of the two exponential costs allows different
tilts and different prices in the two directions.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl.Push

open Finset Real Filter Topology


/-- Bounds for the costs of both clique moves together and the auxiliary tests. -/
structure Prices (ω : Plan) (L p q J K u v : ℝ) : Prop where
  valid : Admissible ω L
  moves : exp (-u + full p J + partialCost q K ω.blue) +
    ω.weight * exp (-v + full q K + partialCost p J ω.red) ≤ L
  other : exp (-v + full q K + partialCost p J ω.blue) +
    ω.weight * exp (-u + full p J + partialCost q K ω.red) ≤ L
  first : exp (full p J + (K * log 1.19 + 0.000001)) ≤ 100000
  second : exp ((J * log 1.19 + 0.000001) + full q K) ≤ 100000
  last : exp ((J + K) * log 1.19 + 0.000002) ≤ 100000

variable {ι : Type} {θ φ L h h' D J K a b u z p q δ γ : ℝ} {H : ℕ} {X S T U : Finset ι}
    {A : Layer ι h} {B : Layer ι h'} {v : ι}

theorem Prices.swap {ω : Plan} (hp : Prices ω L p q J K u z) :
    Prices ω L q p K J z u :=
  ⟨hp.valid,hp.other,hp.moves,by rw [add_comm]; exact hp.second,
    by rw [add_comm]; exact hp.first,by rw [add_comm K]; exact hp.last⟩

structure PairPrices (ω : Pair) (L p q J K u v : ℝ) : Prop where
  shared : Shared ω L
  light : Prices ω.light L p q J K u v
  heavy : Prices ω.heavy ω.margin p q J K u v

namespace Winner

variable (o : Winner H X A B)
include o

theorem measure (i : ι) (hi : 0 < rows H X A B i) (hd : 0 ≤ A.d) : 0 < A.mass i :=
  hd.trans_lt (A.mass_gt o.maximal.total (o.active hi))

/-- The responses at an arbitrary pair of nonnegative tilts. -/
theorem test {x y : ℝ} (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v)
    (hx : -0.19 ≤ x) (hx' : x ≤ 1) (hy : -0.19 ≤ y) (hy' : y ≤ 1)
    (hf : A.SupportedOn T (A.tilt v x)) (hg : B.SupportedOn U (B.tilt v y))
    (hj : Joint H S (A.onSet T) (B.onSet U) (value H X A B * D)) :
    ∑ i ∈ S, rows H X A B i * both H (x * A.corr H v i) (y * B.corr H v i) ≤
      D * A.cost (A.tilt v x) ^ H * B.cost (B.tilt v y) ^ H := by
  refine le_trans (le_of_eq ?_) (o.perturb (ga.nonnegative ha hx hx') (gb.nonnegative hb hy hy')
    hf hg hj)
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hi
  · simp [← hz]
  have hi' : 0 < rows H X B A i := by rw [rows_swap]; exact hi
  rw [A.gain_tilt o.maximal.total ha.pos (ga.mpos ha) (o.measure i hi (ha.ppos.le.trans ga.base)) (o.active hi),
    B.gain_tilt o.swap.maximal.total hb.pos (gb.mpos hb)
      (o.swap.measure i hi' (hb.ppos.le.trans gb.base)) (o.swap.active hi')]
  rfl

theorem unrestricted {x y r s : ℝ} (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v)
    (hx : -0.19 ≤ x) (hx' : x ≤ 1) (hy : -0.19 ≤ y) (hy' : y ≤ 1)
    (hr : A.cost (A.tilt v x) ^ H ≤ exp r) (hs : B.cost (B.tilt v y) ^ H ≤ exp s)
    (hS : S ⊆ X) :
    ∑ i ∈ S, rows H X A B i * both H (x * A.corr H v i) (y * B.corr H v i) ≤
      exp (r + s) := by
  have hc := o.test (S := X) (D := 1) ha hb ga gb hx hx' hy hy' (A.all _) (B.all _)
    (by rw [mul_one]; exact o.max)
  rw [one_mul] at hc
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (both_nn ..)) hS) (hc.trans ?_)
  rw [exp_add]
  exact mul_le_mul hr hs (pow_nonneg (B.cost_nn o.swap.nn (gb.nonnegative hb hy hy')) _) (exp_pos _).le

theorem main_test (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v) (hd : 0 ≤ D)
    (ht : A.SupportedOn T (A.tilt v 1))
    (hj : Joint H S (A.onSet T) B (value H X A B * (D * exp (-u)))) :
    ∑ i ∈ S, rows H X A B i * both H (A.corr H v i) (θ * B.corr H v i) ≤
      D * exp (-u + full p J + partialCost q K θ) := by
  have he := o.test ha hb ga gb (by norm_num) le_rfl (by linarith [hb.positive]) hb.lt_one.le
    ht (B.all (B.tilt v θ)) hj
  simp only [one_mul] at he
  refine he.trans ?_
  rw [exp_add, exp_add, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ga.cost_full ha) (mul_nonneg hd (exp_pos _).le))
    (gb.cost_partial hb)
    (pow_nonneg (B.cost_nn o.swap.nn (gb.nonnegative hb (by linarith [hb.positive]) hb.lt_one.le)) _)
    (by positivity)

theorem move (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v) (hS : S ⊆ X)
    (hj : Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u))) :
    ∑ i ∈ nb A.G S v, rows H X A B i * both H (A.corr H v i) (θ * B.corr H v i) ≤
      exp (-u + full p J + partialCost q K θ) := by
  have he := o.main_test (S := nb A.G X v) (D := 1) (u := u) ha hb ga gb zero_le_one (A.restrict_nb v)
    (by rw [one_mul]; exact hj)
  rw [one_mul] at he
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (both_nn ..)) ?_) he
  intro i hi
  exact mem_nb.mpr ⟨hS (mem_nb.mp hi).1, (mem_nb.mp hi).2⟩

theorem tests {ω : Plan} (ha : Ready H h J a p ω.red) (hb : Ready H h' K b q ω.blue)
    (hd : 0 ≤ A.d) (he : 0 ≤ B.d)
    (hp : Prices ω L p q J K u z) (hg : B.G = A.Gᶜ)
    (ga : A.Good H p v) (gb : B.Good H q v) (hS : S ⊆ X) (hv : v ∈ S)
    (hatom : (A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H) ≤
      value H X A B * (0.00001 * exp (-z)))
    (ra : ∀ v ∈ X, Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u)))
    (rb : ∀ v ∈ X, Joint H (nb B.G X v) (B.onSet (nb B.G B.Y v)) A (value H X A B * exp (-z))) :
    Tests ω L A.G H S (rows H X A B) v (A.corr H v) (B.corr H v) := by
  have hw := hp.valid.bounds.2.2.2.2.1
  change Tests ω L A.G H S (rows H X A B) v (A.corr H v) (B.corr H v)
  constructor
  · have hred := o.move ha hb ga gb hS (ra v (hS hv))
    have hblue := o.swap.move hb ha gb ga hS (u := z)
      (by rw [value_swap H X B A]; exact rb v (hS hv))
    rw [rows_swap H X B A, hg] at hblue
    exact (add_le_add hred (mul_le_mul_of_nonneg_left hblue hw)).trans hp.moves
  · have hj := (singleton_joint (H := H) hd he
      ha.hpos ha.hlt.le hb.hpos hb.hlt.le v).mono hatom
    have hu := o.swap.main_test (S := {v}) (D := 0.00001) (u := z) hb ha gb ga
      (by norm_num) (B.all _) (by rw [value_swap H X B A]; exact hj.swap)
    rw [sum_singleton, rows_swap H X B A] at hu
    refine (mul_le_mul_of_nonneg_left hu hw).trans ?_
    rw [mul_left_comm]
    refine mul_le_of_le_one_right (by norm_num) ?_
    linarith only [hp.moves, hp.valid.bounds.2.2.2.2.2,
      exp_pos (-u + full p J + partialCost q K ω.blue)]
  · have he := o.unrestricted ha hb ga gb (by norm_num) le_rfl le_rfl (by norm_num)
      (ga.cost_full ha) (gb.cost_negative hb) hS
    simp only [one_mul] at he
    exact he.trans hp.first
  · have he := o.unrestricted ha hb ga gb le_rfl (by norm_num) (by norm_num) le_rfl
      (ga.cost_negative ha) (gb.cost_full hb) hS
    simp only [one_mul] at he
    exact he.trans hp.second
  · have he := o.unrestricted ha hb ga gb le_rfl (by norm_num) le_rfl (by norm_num)
      (ga.cost_negative ha) (gb.cost_negative hb) hS
    refine he.trans (le_trans (le_of_eq ?_) hp.last)
    congr 1
    ring

theorem defeats {ω : Pair} (ha : Ready H h J a p ω.light.red) (hb : Ready H h' K b q ω.light.blue)
    (ha₂ : Ready H h J a p ω.light.blue) (hb₂ : Ready H h' K b q ω.light.red)
    (ha₃ : Ready H h J a p ω.heavy.red) (hb₃ : Ready H h' K b q ω.heavy.blue)
    (ha₄ : Ready H h J a p ω.heavy.blue) (hb₄ : Ready H h' K b q ω.heavy.red)
    (hpa : p ≤ A.d) (hqb : q ≤ B.d) (hδ : 0 < δ) (hγ : 0 < γ)
    (la : Locked H X A B δ) (lb : Locked H X B A γ)
    (hp : PairPrices ω L p q J K u z) (hg : B.G = A.Gᶜ)
    (sa : Spread A.ν A.Y a) (sb : Spread B.ν B.Y b)
    (hatom : (A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H) ≤
      value H X A B * (0.00001 * exp (-Max.max u z)))
    (ra : ∀ v ∈ X, Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u)))
    (rb : ∀ v ∈ X, Joint H (nb B.G X v) (B.onSet (nb B.G B.Y v)) A (value H X A B * exp (-z))) :
    False := by
  have hh : 2 ≤ (H : ℝ) := by linarith [ha.large]
  have hd := ha.ppos.le.trans hpa
  have he := hb.ppos.le.trans hqb
  have h₁ := la.small o (o.maximal.center hd hh (ha.corrected sa o.nn o.unit))
  have h₂ := lb.small o.swap (o.swap.maximal.center he hh (hb.corrected sb o.swap.nn o.swap.unit))
  rw [rows_swap H X B A] at h₂
  obtain ⟨S, hS, hm, hs⟩ := good_subset o.row_nn o.row_unit h₁ h₂
  have hvb (i : ι) (hi : i ∈ S) : 0 < rows H X B A i := by
    rw [rows_swap]; exact (hs i hi).1
  have hr (i : ι) (hi : i ∈ S) :=
    A.regular ha.large o.maximal.total hd hδ (o.active (hs i hi).1) (hs i hi).2.1
  have ht (i : ι) (hi : i ∈ S) :=
    B.regular hb.large o.swap.maximal.total he hγ (o.swap.active (hvb i hi)) (hs i hi).2.2
  refine tests_impossible (G := A.G) hp.shared ha.large (A.kernel o.nn H S) (B.kernel o.swap.nn H S)
    o.row_nn (fun i hi ↦ (hs i hi).1) hm (Layer.reference_pos hd hδ) (Layer.reference_pos he hγ)
    (fun i hi ↦ (hr i hi).2) (fun i hi ↦ (ht i hi).2) ?_ ?_ ?_ ?_ ?_
  · intro i j
    unfold Layer.gram
    exact sum_congr rfl fun _ _ ↦ by ring
  · intro i j
    unfold Layer.gram
    exact sum_congr rfl fun _ _ ↦ by ring
  · exact (mass_mono o.row_nn hS).trans_eq o.row_unit
  all_goals
    intro v hv
    have ga : A.Good H p v :=
      ⟨o.nn, o.unit, hpa.trans (A.mass_gt o.maximal.total (o.active (hs v hv).1)).le, hpa, (hr v hv).1⟩
    have gb : B.Good H q v :=
      ⟨o.swap.nn, o.swap.unit, hqb.trans (B.mass_gt o.swap.maximal.total (o.swap.active (hvb v hv))).le,
        hqb, (ht v hv).1⟩
    have hval : 0 ≤ value H X A B := o.pos.le
    have hn (x : ℝ) (hx : x ≤ Max.max u z) :
        (A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H) ≤
          value H X A B * (0.00001 * exp (-x)) :=
      hatom.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg hx)) (by norm_num)) hval)
  · refine ⟨o.tests ha hb hd he hp.light hg ga gb hS hv (hn z (le_max_right ..)) ra rb, ?_⟩
    rw [← hg,rows_swap H X A B]
    refine o.swap.tests hb₂ ha₂ he hd hp.light.swap (by rw [hg,compl_compl]) gb ga hS hv ?_ ?_ ?_
    · rw [mul_comm _ ((_ : ℝ)^(_ : ℝ)),value_swap H X B A]
      exact hn u (le_max_left ..)
    · rw [value_swap H X B A]; exact rb
    · rw [value_swap H X B A]; exact ra
  · refine ⟨o.tests ha₃ hb₃ hd he hp.heavy hg ga gb hS hv (hn z (le_max_right ..)) ra rb, ?_⟩
    rw [← hg,rows_swap H X A B]
    refine o.swap.tests hb₄ ha₄ he hd hp.heavy.swap (by rw [hg,compl_compl]) gb ga hS hv ?_ ?_ ?_
    · rw [mul_comm _ ((_ : ℝ)^(_ : ℝ)),value_swap H X B A]
      exact hn u (le_max_left ..)
    · rw [value_swap H X B A]; exact rb
    · rw [value_swap H X B A]; exact ra

end Winner

/-- Deleting a proper subset of the columns is an induction step. -/
theorem Winner.spread (o : Winner H X A B) (ha : Ready H h J a p θ)
    {η : ℝ} (he : 2 * a * J = η)
    (cut : ∀ T ⊂ A.Y, Joint H X (A.onSet T) B
      (value H X A B * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η))) : Spread A.ν A.Y a := by
  refine o.maximal.spread ha.hlt (η := η)
    (by rw [mul_assoc, ha.match_pow, he]) ?_
  intro T ht
  have hc : Joint H X (A.onSet T) B (value H X A B * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η)) := by
    rcases eq_or_ssubset_of_subset ht with h | h
    · subst T
      have hy : 0 < (A.Y.card : ℝ) := by
        obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
          rw [o.unit]; norm_num)
        exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
      rw [div_self (Real.rpow_pos_of_pos hy η).ne', mul_one]
      exact o.max
    exact cut T h
  have hy : 0 < (A.Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
      rw [o.unit]; norm_num)
    exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
  have hc' := o.solo (Layer.cut_nn T) (A.restrict ht) hc
  refine (mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg (by positivity) η)).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy η).ne']


end DiagonalRamseyImpl.Push
