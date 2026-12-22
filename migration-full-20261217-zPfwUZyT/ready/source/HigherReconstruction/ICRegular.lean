import HigherReconstruction.ICReduce
import HigherReconstruction.HEHom

/-!
# Specialized two-regularity and the precise kernel of the lifted endomorphism map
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
variable (p : QuotMap t q)
include p

theorem pair {x y : R} (h : Weak U [y,x,t]) : Pair (σ x) (σ y) V := by
  letI : Module R V := Module.compHom V σ
  let u : U →ₗ[R] V := {
    toFun := q
    map_add' := map_add _
    map_smul' := fun r m => map_smulₛₗ q r m }
  have e : Principal t u := ⟨p.onto,p.ker⟩
  have r := e.regular h
  exact ⟨r.first,r.second⟩

theorem end_kernel (h : Cech.Time.Regular t U)
    {ρ : Module.End R U →+* Module.End S V} (hr : ∀ a x, ρ a (q x) = q (a x))
    (a : Module.End R U) : ρ a = 0 ↔ ∃ b : Module.End R U, t • b = a := by
  letI : Module R V := Module.compHom V σ
  let u : U →ₗ[R] V := {
    toFun := q
    map_add' := map_add _
    map_smul' := fun r m => map_smulₛₗ q r m }
  have e : Principal t u := ⟨p.onto,p.ker⟩
  constructor
  · intro z
    exact divided e h a fun x => (hr a x).symm.trans (LinearMap.congr_fun z _)
  · rintro ⟨b,rfl⟩
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    exact (hr _ x).trans ((p.ker _).mpr ⟨b x,rfl⟩)

theorem end_cut (h : Cech.Time.Regular t U)
    (lifted : ∀ b : Module.End S V, ∃ a : Module.End R U, ∀ x, q (a x) = b (q x)) :
    ∃ ρ : (Module.End R U)ᵐᵒᵖ →+* (Module.End S V)ᵐᵒᵖ,
      Cut t ρ ∧ ∀ a x, (ρ a).unop (q x) = q (a.unop x) := by
  obtain ⟨r,hr⟩ := p.reduction
  refine ⟨r.op,⟨?_,?_,?_⟩,fun a => hr a.unop⟩
  · intro b
    obtain ⟨a,ha⟩ := lifted b.unop
    refine ⟨MulOpposite.op a,MulOpposite.unop_injective ?_⟩
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    exact (hr a x).trans (ha x)
  · intro a
    constructor
    · intro z
      obtain ⟨b,hb⟩ := (p.end_kernel h hr a.unop).mp (congrArg MulOpposite.unop z)
      exact ⟨MulOpposite.op b,MulOpposite.unop_injective hb⟩
    · rintro ⟨b,rfl⟩
      exact MulOpposite.unop_injective ((p.end_kernel h hr _).mpr ⟨b.unop,rfl⟩)
  · intro a z
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro x
    apply h
    change t • a.unop x = t • (0:U)
    rw [smul_zero]
    exact LinearMap.congr_fun (congrArg MulOpposite.unop z) x

#print axioms pair
#print axioms end_kernel
#print axioms end_cut
end QuotMap

end HigherReconstruction.FiniteQuotient.Central

