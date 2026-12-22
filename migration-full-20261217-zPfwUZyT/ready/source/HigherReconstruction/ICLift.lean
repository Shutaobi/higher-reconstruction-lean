import HigherReconstruction.ICRegular

/-!
# Lifting every actual endomorphism through the two annihilator powers
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 26000
variable {R S U V : Type u} [CommRing R] [CommRing S]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V]
    {t : R} {σ : R →+* S} {q : U →ₛₗ[σ] V}
open HigherReconstruction.D5Contact.Formal.Geometry
open Fibre.FibreLift Recognition.Periodic.Depth


namespace QuotMap
variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R U] {x y : R}
    (p : QuotMap t q)
include p

theorem lift_all (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hU : Weak U [t,y,x]) (hE : Weak (Module.End R U) [t,y,x])
    (nx : NullPower U t x) (ny : NullPower U t y)
    (b : Module.End S V) : ∃ a : Module.End R U, ∀ m, q (a m)=b (q m) := by
  letI : Module R V := Module.compHom V σ
  let u : U →ₗ[R] V := {
    toFun := q
    map_add' := map_add _
    map_smul' := fun r m => map_smulₛₗ q r m }
  let v : U →ₗ[R] V := {
    toFun m := b (q m)
    map_add' := fun m n => by rw [map_add,map_add]
    map_smul' := fun r m => by rw [map_smulₛₗ,map_smul];rfl }
  exact lift_original (q:=u) ⟨p.onto,p.ker⟩ hx hy hU hE nx ny v

theorem regular_cut (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hU : Weak U [t,y,x]) (hE : Weak (Module.End R U) [t,y,x])
    (nx : NullPower U t x) (ny : NullPower U t y) :
    ∃ ρ : (Module.End R U)ᵐᵒᵖ →+* (Module.End S V)ᵐᵒᵖ,
      Cut t ρ ∧ ∀ a z, (ρ a).unop (q z) = q (a.unop z) :=
  p.end_cut (regular_head (time_first hx hy hU)) (p.lift_all hx hy hU hE nx ny)

#print axioms lift_all
#print axioms regular_cut
end QuotMap

end HigherReconstruction.FiniteQuotient.Central

