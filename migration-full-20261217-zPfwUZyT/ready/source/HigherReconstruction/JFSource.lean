import HigherReconstruction.JFCover
import HigherReconstruction.ILFrame

/-!
# §7.4 construction of the actual order and its matrix factorization
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



namespace OneCurve

/-- Data for one *fixed* extraction, not an assertion that arbitrary
schemes have these properties. The cited vanishing and tilting inputs
share one cover. Only the ambient ring and S→R require compatible
coefficient algebras. No additional module action by S is supplied. -/
structure Input (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsDomain R] [AddCommGroup M] [Module R M] where
  S : Type u
  [ring : CommRing S]
  [localRing : IsLocalRing S]
  [noetherian : IsNoetherianRing S]
  [domain : IsDomain S]
  [coeff : Algebra k S]
  [quotient : Algebra S R]
  [base : IsScalarTower k S R]
  sys : Depth.Parameters S 4
  eqn : Hyp S R
  normal : Height.Normal R
  res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))
  sections : Sections R
  murayama : sections.Murayama
  vdb : sections.VdB M

namespace Input
attribute [local instance] ring localRing noetherian domain coeff quotient base
variable (D : Input k R M)
include D

theorem push : Push R M := D.sections.push D.normal D.murayama D.vdb

theorem finite : Module.Finite R M := D.push.finite
theorem noFree : IsEmpty (Corner R M) := D.push.noFree

def action : Module D.S M := Module.compHom M (algebraMap D.S R)
attribute [local instance] action

omit [IsNoetherianRing R] in
theorem tower : IsScalarTower D.S R M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] tower
variable [Module k M] [IsScalarTower k R M]

omit [IsNoetherianRing R] in
theorem scalar : IsScalarTower k D.S M := by
  apply IsScalarTower.of_algebraMap_smul
  intro a x
  rw [←IsScalarTower.algebraMap_smul R (algebraMap k D.S a) x,
    ←IsScalarTower.algebraMap_apply k D.S R,IsScalarTower.algebraMap_smul]

theorem singular : ¬ regularSystem (maximalIdeal R) := D.push.closedSingular D.sys D.eqn k

variable [IsAdicComplete (maximalIdeal R) R] (iw : IW223.{u})

def order : Order k R M := D.push.order D.sys D.eqn D.normal iw D.res D.singular

theorem ambient : (D.order iw).S = D.S := rfl

theorem residual : (D.order iw).res = D.res := rfl

def model : letI := D.finite; letI : Module (D.order iw).S M := D.action; (D.order iw).Model := by
  letI := D.finite
  letI : Module (D.order iw).S M := D.action
  letI : IsScalarTower (D.order iw).S R M := D.tower
  exact (D.order iw).model

#print axioms push
#print axioms finite
#print axioms noFree
#print axioms action
#print axioms tower
#print axioms scalar
#print axioms singular
#print axioms order
#print axioms ambient
#print axioms residual
#print axioms model
end Input
end OneCurve
end HigherReconstruction.PeifferBar.Adjoined.Modifying

