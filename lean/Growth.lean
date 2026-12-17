import Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup

namespace DiagonalRamseyImpl.Astra.Direct
open Filter Real

/-- The set defining the Ramsey number is inhabited at every order. -/
theorem leastForcing (k : ℕ) : IsLeast {n | Forces k n} (diagonal k) := by
  obtain ⟨C,h⟩ := unequal
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (0.56650500947 * ((k : ℝ) + k) + C))
  have ne : {m | Forces k m}.Nonempty := by
    refine ⟨n, ?_⟩
    intro f
    obtain ⟨T, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := h k k n hn f
    · exact ⟨T,hs,true,ht⟩
    · exact ⟨T,hs,false,ht⟩
  exact ⟨Nat.sInf_mem ne, fun _ h' ↦ Nat.sInf_le h'⟩

/-- The limsup bound at the unrounded exponential rate. -/
theorem growth :
    limsup (fun k : ℕ ↦ (diagonal k : ℝ) ^ (k : ℝ)⁻¹) atTop ≤
      Real.exp (56650500947 / 50000000000 : ℝ) := by
  by_contra! h
  obtain ⟨b,hb,hL⟩ := exists_between h
  have hb0 := (lt_trans (Real.exp_pos _) hb).le
  obtain ⟨K,hK⟩ := endpointRamsey b hb
  apply hL.not_ge
  refine limsup_le_of_le (isCoboundedUnder_le_of_le (x := 0) _ (fun k ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk hk0
  have hd : (diagonal k : ℝ) ≤ b^k :=
    (Nat.cast_le.mpr (hK k hk)).trans (Nat.floor_le (pow_nonneg hb0 k))
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hd (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq
    (Real.pow_rpow_inv_natCast hb0 hk0.ne')

#print axioms leastForcing
#print axioms growth
end DiagonalRamseyImpl.Astra.Direct
