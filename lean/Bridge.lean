module
public import FlexIntervals
public import Late
public import Blocks
public import Ramsey

/- Reuse the checked grids and admissible plans across the change to the tail estimate. -/
@[expose] public section
namespace DiagonalRamseyImpl.Astra.Direct.Broad

def liftProfile (P : Twin.Profile) : Flex.Profile :=
  ⟨P.z,P.C,P.A,P.B,P.w,P.A',P.D,P.r⟩

theorem lift_profile {P : Twin.Profile} (h : P.Valid) : (liftProfile P).Valid :=
  ⟨le_trans (by norm_num : (0.13:ℝ) ≤ 0.2) h.zlo, h.zhi,h.clo,h.chi,h.alo,h.ahi,h.blo,h.bhi,
    h.alo',h.ahi',h.dlo,h.dhi,h.rlo,h.wlo,h.whi,h.compact⟩

def promote (t : Cert.Offer) : Cert.Fluid.Offer := ⟨t.red,t.blue,t.ratio,t.limit,t.lr,t.lb⟩

theorem promote_valid {t : Cert.Offer} (h : t.Valid) : (promote t).Valid := by
  obtain ⟨P,z,r,hp,hq,a,b,c,d,e⟩ := h.price
  exact ⟨h.red,h.blue,h.lr,h.lb,liftProfile P,z,r,lift_profile hp,lift_profile hq,a,b,c,d,e⟩

theorem lift_grid {P : Twin.Profile} {vs : List (ℤ×ℤ)} {a : ℚ} (h : P.grid a vs) :
    (liftProfile P).grid a vs := by
  induction vs generalizing a with
  | nil => contradiction
  | cons v vs ih =>
    rw [Twin.Profile.grid, Bool.and_eq_true,Bool.or_eq_true] at h
    rw [Flex.Profile.grid, Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨h.1,h.2.imp_right (fun t => ih t)⟩

theorem flexstart (P : Packed) {Q : Flex.Profile} {vs : List (ℤ × ℤ)}
    (hq : liftProfile P.eval = Q) (h : P.grid (-204800000) vs) : Q.grid (-2048) vs := by
  subst Q
  exact lift_grid (Packed.start P rfl h)

#print axioms promote_valid
#print axioms flexstart
end DiagonalRamseyImpl.Astra.Direct.Broad
