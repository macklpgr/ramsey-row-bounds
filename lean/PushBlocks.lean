module
public import PushPacked

/- Independent blocks keep the expensive grid reductions small. -/
@[expose] public section
namespace DiagonalRamseyImpl.Astra.Direct.PushProof.Packed

def cells (P : Packed) (a b : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (a = b)
  | v :: vs => P.patch a v.1 v.2 && cells P v.1 b vs

theorem link {P : Packed} {a b : ℤ} {vs ws : List (ℤ × ℤ)}
    (h : P.cells a b vs) (g : P.grid b ws) :
    P.grid a (vs ++ ws) := by
  induction vs generalizing a with
  | nil =>
    rw [cells, decide_eq_true_eq] at h
    subst a
    exact g
  | cons v vs ih =>
    rw [cells, Bool.and_eq_true] at h
    rw [List.cons_append,grid,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨h.1,Or.inr (ih h.2)⟩

#print axioms link
end DiagonalRamseyImpl.Astra.Direct.PushProof.Packed
