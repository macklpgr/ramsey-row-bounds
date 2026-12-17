import PushResult

namespace DiagonalRamseyImpl.Astra.Direct
open Cert (scale Line Covered family val val_add val_nn ref_sound diagonal_log)
open Real SummitProof
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The unrounded growth rate from the unconditional family, with any strict slack. -/
theorem endpoint {b : ℝ} (hb : Real.exp (56650500947 / 50000000000 : ℝ) < b) :
    EventualUpper b := by
  have hs : Supported (family SummitProof.full) (val 56650500947) (val 56650500947) :=
    ref_sound (xs := SummitProof.full) (i := 0) (by decide +kernel)
  have hpos := lt_trans (Real.exp_pos _) hb
  apply Push.finish SummitProof.closed hs (val_nn _) hpos
  apply (Real.lt_log_iff_exp_lt hpos).mpr
  norm_num [Cert.val, Cert.scale] at hb ⊢
  exact hb

theorem endpointRamsey : ∀ b : ℝ, Real.exp (56650500947 / 50000000000 : ℝ) < b →
    ∃ K : ℕ, ∀ k ≥ K, diagonal k ≤ ⌊b^k⌋₊ :=
  fun _ h => bound (endpoint h)

theorem precision : EventualUpper 3.1049885226 := by
  apply endpoint
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
  have ht := diagonal_log (n := 31049885226) (d := 10000000000) (x := 113301001894)
    (by decide +kernel) (by decide) (by decide)
  norm_num [Cert.val, Cert.scale] at ht ⊢
  exact ht

theorem precisionRamsey : ∃ K : ℕ, ∀ k ≥ K, diagonal k ≤ ⌊(3.1049885226 : ℝ)^k⌋₊ :=
  bound precision

theorem precisionColours : ∃ K : ℕ, ∀ k ≥ K,
    ∀ f : Fin ⌊(3.1049885226 : ℝ)^k⌋₊ → Fin ⌊(3.1049885226 : ℝ)^k⌋₊ → Bool,
      ∃ T : Finset (Fin ⌊(3.1049885226 : ℝ)^k⌋₊), T.card = k ∧
        ∃ c : Bool, ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = c :=
  monochromatic precision

#print axioms endpointRamsey
#print axioms precisionRamsey
#print axioms precisionColours
end DiagonalRamseyImpl.Astra.Direct

namespace DiagonalRamseyImpl.Astra.Direct
open Cert (scale family val ref_sound)
open Finset Real
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

open SummitProof
/-- All order pairs, in the original colouring language. -/
theorem unequal : ∃ C : ℝ, ∀ k m n : ℕ,
    exp (0.56650500947 * ((k : ℝ) + m) + C) < n →
    ∀ f : Fin n → Fin n → Bool, ∃ T : Finset (Fin n),
    (T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = true) ∨
    (T.card = m ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = false) := by
  obtain ⟨C,hfit⟩ := closed.uniform.exists
  have hs : Supported (family full) (val 56650500947) (val 56650500947) :=
    ref_sound (xs := full) (i := 0) (by decide +kernel)
  refine ⟨C, ?_⟩
  intro k m n hn f
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ x ≠ y ∧ f (min x y) (max x y) = true
      symm := ⟨fun x y hxy ↦ ⟨hxy.1.symm, by rw [min_comm, max_comm]; exact hxy.2⟩⟩
      loopless := ⟨fun _ q ↦ q.1 rfl⟩ }
  have force : ∃ S, G.IsNClique k S ∨ Gᶜ.IsNClique m S := by
    by_contra! he
    have h₁ : Avoid G univ k := fun S _ ↦ (he S).1
    have h₂ : Avoid Gᶜ univ m := fun S _ ↦ (he S).2
    have ht : (n : ℝ) ≤ exp (val 56650500947*k + val 56650500947*m + C) := by
      simpa using hs C G (hfit G) _ _ _ h₁ h₂
    have heq : val 56650500947*k + val 56650500947*m =
        0.56650500947 * ((k : ℝ) + m) := by
      dsimp [Cert.val, Cert.scale]
      ring
    rw [heq] at ht
    exact hn.not_ge ht
  obtain ⟨T,hT|hT⟩ := force
  · refine ⟨T,Or.inl ⟨hT.2,?_⟩⟩
    intro x hx y hy hxy
    have ha : G.Adj x y := hT.1 hx hy hxy.ne
    simpa only [min_eq_left hxy.le, max_eq_right hxy.le] using ha.2
  · refine ⟨T,Or.inr ⟨hT.2,?_⟩⟩
    intro x hx y hy hxy
    have ha : Gᶜ.Adj x y := hT.1 hx hy hxy.ne
    rw [SimpleGraph.compl_adj] at ha
    cases hc : f x y with
    | false => rfl
    | true =>
      exfalso
      apply ha.2
      exact ⟨hxy.ne,by rw [min_eq_left hxy.le, max_eq_right hxy.le,hc]⟩

theorem allOrders : ∃ C : ℝ, ∀ k : ℕ,
    diagonal k ≤ ⌊exp ((1.13301001894 : ℝ)*k + C)⌋₊ + 1 := by
  obtain ⟨C,h⟩ := unequal
  refine ⟨C, fun k ↦ ?_⟩
  let n := ⌊exp ((1.13301001894 : ℝ)*k+C)⌋₊ + 1
  have hn : exp (0.56650500947 * ((k : ℝ)+k) + C) < (n : ℝ) := by
    rw [show (0.56650500947 : ℝ) * ((k : ℝ)+k) = 1.13301001894*k by ring]
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  suffices hf : Forces k n from Nat.sInf_le (s := {n | Forces k n}) hf
  intro f
  obtain ⟨T,⟨hc,ht⟩|⟨hc,ht⟩⟩ := h k k n hn f
  · exact ⟨T,hc,true,ht⟩
  · exact ⟨T,hc,false,ht⟩

#print axioms unequal
#print axioms allOrders
end DiagonalRamseyImpl.Astra.Direct
