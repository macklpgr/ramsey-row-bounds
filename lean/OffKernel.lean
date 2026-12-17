module
public import Astra.Starting

/-!
Two local estimates at one density can also be interpolated before descent.
A single block and a supporting line is Tanaka's original Cover constructor.
-/
@[expose] public section
namespace DiagonalRamseyImpl.Astra.Off
open Cert Real Filter
set_option maxHeartbeats 2000000

theorem interpolate {Γ : Set (ℝ × ℝ)} {p u v a b A B θ : ℝ}
    (h : Density Γ p u v) (g : Density Γ p a b)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (ha : θ * u + (1 - θ) * a ≤ A) (hb : θ * v + (1 - θ) * b ≤ B) :
    Density Γ p A B := by
  intro L
  filter_upwards [h L, g L] with C hC gC
  intro n G hf S k l hk hl hd
  exact mix_exp ht ht' ha hb (hC G hf S k l hk hl hd)
    (gC G hf S k l hk hl hd) (by linarith)

structure Duo where
  θ : ℕ
  left : Block
  right : Block

def Duo.check (xs : List Line) (x : Line) (z : Duo) : Bool :=
  let u := z.left.top.out
  let v := z.right.top.out
  decide (u.p = v.p ∧ u.p < scale ∧ z.θ ≤ scale ∧
    z.θ * u.u + (scale - z.θ) * v.u ≤ scale * x.a ∧
    z.θ * u.v + (scale - z.θ) * v.v ≤ scale * x.b) &&
    plus scale (scale - u.p) x.b && z.left.check xs && z.right.check xs

theorem Duo.sound {xs : List Line} {x : Line} {z : Duo} (hx : x ∈ xs)
    (h : z.check xs x) : Improves (family xs) (val x.a) (val x.b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hp', ht, ha, hb⟩, hg⟩, hl⟩, hr⟩ := h
  have hv := Block.sound hr
  unfold Claim.Valid at hv
  rw [← hp] at hv
  exact (interpolate (Block.sound hl) hv (val_nn _) (val_le_one ht)
    (mix_le ht ha) (mix_le ht hb)).improves
      (List.mem_map.mpr ⟨x, hx, rfl⟩) (greedy_log hg hp')

inductive Piece where
  | fromLine (z : Cover)
  | fromPair (z : Duo)

def Piece.check (xs : List Line) (x : Line) : Piece → Bool
  | .fromLine z => z.check xs x
  | .fromPair z => z.check xs x

def checks (xs : List Line) : List Line → List Piece → Bool
  | [], [] => true
  | y :: ys, z :: zs => z.check xs y && checks xs ys zs
  | _, _ => false

theorem sound {xs ys : List Line} {zs : List Piece} (h : checks xs ys zs) :
    Covered xs ys := by
  induction ys generalizing zs with
  | nil => simp [Covered]
  | cons y ys ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨hz, ht⟩ := Bool.and_eq_true _ _ |>.mp h
      intro x hx hm
      rcases List.mem_cons.mp hx with rfl | hx
      · cases z with
        | fromLine c => exact Cover.sound (z := c) hm hz
        | fromPair d => exact Duo.sound (z := d) hm hz
      · exact ih ht x hx hm

theorem assemble {xs ys : List Line} (h : Covered (ys ++ xs) ys)
    (c : ClosedFamily (family xs)) : ClosedFamily (family (ys ++ xs)) := by
  apply Covered.close
  apply h.append
  intro y hy _
  have hm : y.real ∈ family xs := List.mem_map.mpr ⟨y, hy, rfl⟩
  filter_upwards [c.improve _ hm] with δ hδ
  filter_upwards [hδ] with C hc
  intro n G hf
  apply hc G
  intro z hz
  apply hf
  change z ∈ (ys ++ xs).map Line.real
  rw [List.map_append]
  exact List.mem_append_right _ hz

#print axioms interpolate
#print axioms sound
#print axioms assemble
end DiagonalRamseyImpl.Astra.Off
