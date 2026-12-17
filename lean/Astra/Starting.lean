/-
Adapted from Toru Tanaka's MIT-licensed diagonal-ramsey-bound, revision
d4c86f1d9d70b650e6f0175f1dd542f06734247d. See ../UPSTREAM-LICENSE.
-/
module

public import DiagonalRamseyImpl.Witnesses
public import DiagonalRamseyImpl.Grids

/-!
# An upper bound for diagonal Ramsey numbers

Expose the intermediate closed family with the two original profile proofs.
-/

@[expose] public section

namespace DiagonalRamseyImpl.Astra

open Cert Twin Real

set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

private theorem balanced_valid : balanced.Valid := by
  let P : Profile := ⟨0.28, 0.820173149, 0.463936364, 0.493534787, 0.010245403, 0.463936364, 0, 1⟩
  have hp : P.check balancedGrid := by decide +kernel
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    P, 0.28, 1, Profile.check_sound hp, Profile.check_sound hp, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [P, balanced, Offer.plan, val, scale]

private theorem unequal_valid : unequal.Valid := by
  let P : Profile := ⟨0.272047, 0.896035, 0.582216, 0.487749, 0.009215, 0.403636, 0.00052, 1⟩
  have hp : P.check redGrid := by decide +kernel
  have hq : (P.turn 0.21955234 1.36926654).check blueGrid := by decide +kernel
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    P, 0.21955234, 1.36926654, Profile.check_sound hp, Profile.check_sound hq, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [P, unequal, Offer.plan, val, scale]

private theorem parameters : Verified menu := by
  intro c hc
  simp only [menu, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact balanced_valid
  · exact unequal_valid

theorem starting : ClosedFamily (family candidates) :=
  (covered parameters).close
#print axioms starting
end DiagonalRamseyImpl.Astra
