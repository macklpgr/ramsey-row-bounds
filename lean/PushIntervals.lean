/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound,
revision d4c86f1d9d70b650e6f0175f1dd542f06734247d. See UPSTREAM-LICENSE.
The Push namespace permits partial tilts down to 0.13.
-/
module

public import PushFinalPrices
public import DiagonalRamseyImpl.Checker

/-!
# Certifying a simultaneous family of degree intervals

Each entry certifies an interval by its two endpoints. The join rule
extends a list of consecutive intervals to the entire middle range.
One greedy step suffices on either side.
-/

@[expose] public section

namespace DiagonalRamseyImpl.Cert.Pushh

open Real DiagonalRamseyImpl.Push


/-- Each offer certifies a weighted sum of move prices. -/
def Verified (menu : List PairOffer) : Prop :=
  ∀ c ∈ menu, c.Valid

/-- The red and blue thresholds have this sum. -/
def total := 99999990000

/-- A slack smaller than a third of the gap between the sum and one. -/
def pad := 1000

lemma pad_pos : 0 < val pad := val_pos (by decide)

private lemma sum_small : val total + 3 * val pad < 1 := by norm_num [val, total, pad, scale]

private lemma pairSum {p : ℕ} (h : p ≤ total) : val p + val (total - p) = val total := by
  rw [← val_add, Nat.add_sub_of_le h]

lemma costs {j k a d u : ℕ} (h : j * a + k * d ≤ (scale + j + k) * u) :
    val j * val a + val k * val d ≤ (1 + val j + val k) * val u := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

/-- From a red threshold p on the left to r on the right, with blue thresholds
decreasing in the opposite direction. Two anchors pay for the terminal sets.
The third global reference i allows interpolation after projection. -/
structure Segment where
  r : ℕ
  offer : PairOffer
  j : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  red : Anchor
  blue : Anchor
  u : ℕ
  v : ℕ
  i : ℕ
  t : ℕ
  lo : PairEnd
  hi : PairEnd

namespace Segment

def check (xs : List Line) (menu : List PairOffer) (x : Line) (p : ℕ) (s : Segment) : Bool :=
  let y := ref xs s.i
  decide (s.offer ∈ menu ∧ p < s.r ∧ s.r ≤ total ∧
    0 < s.j ∧ 0 < s.k ∧ s.j + excess ≤ 563000000000 ∧ s.k + excess ≤ 563000000000 ∧
    s.j * s.a + s.k * s.blue.c ≤ (scale + s.j + s.k) * s.u ∧
    s.k * s.b + s.j * s.red.c ≤ (scale + s.k + s.j) * s.v ∧
    s.i / 2 < xs.length ∧ 0 < s.t ∧ s.t ≤ scale ∧
    s.t * s.u + (scale - s.t) * y.a ≤ scale * x.a ∧
    s.t * s.v + (scale - s.t) * y.b ≤ scale * x.b) &&
  s.red.check xs s.a && s.blue.check xs s.b &&
  s.lo.check p (total - p) s.j s.k s.a s.b s.offer &&
  s.hi.check s.r (total - s.r) s.j s.k s.a s.b s.offer

theorem sound {xs : List Line} {menu : List PairOffer} {x : Line} {p : ℕ} {s : Segment}
    (hv : Verified menu) (h : s.check xs menu x p) :
    s.r ≤ total ∧ Band (family xs) (val p + val pad) (val (total - s.r) + val pad)
      (val x.a) (val x.b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm,hpr,hr,hj,hk,hj',hk',hu,hv',hi,ht,ht',ha,hb⟩,
    hred⟩,hblue⟩,hlo⟩,hhi⟩ := h
  have cap {k : ℕ} (h : k ≤ 563000000000) : val k ≤ 5.63 :=
    (val_mono h).trans (by norm_num [val, scale])
  obtain ⟨hp,_,hl⟩ := PairEnd.sound hlo (hv _ hm) (cap hj') (cap hk')
  obtain ⟨_,hs,hh⟩ := PairEnd.sound hhi (hv _ hm) (cap hj') (cap hk')
  have hu₀ := costs hu
  have hv₀ := costs hv'
  rw [add_right_comm (1 : ℝ)] at hv₀
  refine ⟨hr, Band.mix (θ := val s.t) ?_ (ref_sound hi) (val_pos ht)
    (val_le_one ht') (mix_le ht' ha) (mix_le ht' hb)⟩
  have he := pairSum (hpr.le.trans hr)
  refine wide (val_pos hj) (val_pos hk) (val_pos (by decide : 0 < excess))
    (val_pos (by decide : 0 < excess)) pad_pos hp hs (val_lt hpr)
    (he.trans (pairSum hr).symm) (by rw [he]; exact sum_small) hl hh
    ?_ ?_ (val_nn _) (val_nn _) hu₀ hv₀
  · rw [mul_div_cancel_left₀ _ (val_pos hj).ne']
    exact Anchor.sound hred
  · rw [mul_div_cancel_left₀ _ (val_pos hk).ne']
    exact Anchor.sound hblue

end Segment


def intervals (xs : List Line) (menu : List PairOffer) (x : Line) (p r : ℕ) : List Segment → Bool
  | [] => false
  | s :: ss => s.check xs menu x p && (if ss.isEmpty then s.r == r else intervals xs menu x s.r r ss)

theorem intervals_sound {xs : List Line} {menu : List PairOffer} {x : Line} {p r : ℕ}
    {ss : List Segment} (hv : Verified menu) (h : intervals xs menu x p r ss) :
    Band (family xs) (val p + val pad) (val (total - r) + val pad) (val x.a) (val x.b) := by
  induction ss generalizing p with
  | nil => contradiction
  | cons s ss ih =>
    rw [intervals, Bool.and_eq_true] at h
    obtain ⟨hr,hs⟩ := Segment.sound hv h.1
    have ht := h.2
    split at ht
    · have he := eq_of_beq ht
      rwa [← he]
    exact (ih ht).join hs (val_nn _) (val_nn _)
      (by linarith only [pairSum hr, sum_small, pad_pos])

/-- Middle interval plus the two strict greedy tests for a global line. -/
structure SweepProof where
  p : ℕ
  r : ℕ
  steps : List Segment

def SweepProof.check (xs : List Line) (menu : List PairOffer) (x : Line) (w : SweepProof) : Bool :=
  let q := total - w.r
  decide (w.p + pad < scale ∧ q + pad < scale) &&
  plus scale (scale - (w.p + pad)) x.b && plus scale (scale - (q + pad)) x.a &&
  intervals xs menu x w.p w.r w.steps

theorem SweepProof.sound {xs : List Line} {menu : List PairOffer} {x : Line} {w : SweepProof}
    (hv : Verified menu) (h : w.check xs menu x) :
    Improves (family xs) (val x.a) (val x.b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hq⟩,hb⟩,ha⟩,hi⟩ := h
  exact (intervals_sound hv hi).improves (val_nn _) (val_nn _)
    (by rw [← val_add]; exact greedy_log ha hq)
    (by rw [← val_add]; exact greedy_log hb hp)

def sweeps (xs : List Line) (menu : List PairOffer) : List Line → List SweepProof → Bool
  | [], [] => true
  | x :: ys, w :: ws => w.check xs menu x && sweeps xs menu ys ws
  | _, _ => false

theorem covered_of_sweeps {xs ys : List Line} {menu : List PairOffer} {ws : List SweepProof}
    (hv : Verified menu) (h : sweeps xs menu ys ws) : Covered xs ys := by
  induction ys generalizing ws with
  | nil => simp [Covered]
  | cons x ys ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨hw, ht⟩ := Bool.and_eq_true _ _ |>.mp h
      intro y hy hm
      rcases List.mem_cons.mp hy with rfl | hy
      · exact SweepProof.sound hv hw
      · exact ih ht y hy hm

end DiagonalRamseyImpl.Cert.Pushh
