module
public import Gate

/- The floor bound for edge colourings read on ordered pairs. -/
@[expose] public section
namespace DiagonalRamseyImpl.Astra.Direct

def Forces (k n : ℕ) : Prop :=
  ∀ f : Fin n → Fin n → Bool,
    ∃ T : Finset (Fin n), T.card = k ∧
      ∃ c : Bool, ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = c

noncomputable def diagonal (k : ℕ) : ℕ := sInf {n | Forces k n}

theorem monochromatic {b : ℝ} (h : EventualUpper b) :
    ∃ K : ℕ, ∀ k ≥ K, Forces k ⌊b^k⌋₊ := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K, fun k hk f ↦ ?_⟩
  let G : SimpleGraph (Fin ⌊b^k⌋₊) :=
    { Adj := fun x y ↦ x ≠ y ∧ f (min x y) (max x y) = true
      symm := ⟨fun x y hxy ↦ ⟨hxy.1.symm, by rw [min_comm, max_comm]; exact hxy.2⟩⟩
      loopless := ⟨fun _ q ↦ q.1 rfl⟩ }
  obtain ⟨T,hT|hT⟩ := hK k _ hk (Nat.lt_floor_add_one _) G
  · refine ⟨T,hT.2,true,?_⟩
    intro x hx y hy hxy
    have ha : G.Adj x y := hT.1 hx hy hxy.ne
    simpa only [min_eq_left hxy.le, max_eq_right hxy.le] using ha.2
  · refine ⟨T,hT.2,false,?_⟩
    intro x hx y hy hxy
    have ha : Gᶜ.Adj x y := hT.1 hx hy hxy.ne
    rw [SimpleGraph.compl_adj] at ha
    cases hc : f x y with
    | false => rfl
    | true =>
      exfalso
      apply ha.2
      exact ⟨hxy.ne,by rw [min_eq_left hxy.le, max_eq_right hxy.le,hc]⟩

theorem bound {b : ℝ} (h : EventualUpper b) :
    ∃ K : ℕ, ∀ k ≥ K, diagonal k ≤ ⌊b^k⌋₊ := by
  obtain ⟨K,hK⟩ := monochromatic h
  exact ⟨K, fun k hk ↦ Nat.sInf_le (s := {n | Forces k n}) (hK k hk)⟩

#print axioms bound
end DiagonalRamseyImpl.Astra.Direct
