import HigherReconstruction.IRGenerator
import HigherReconstruction.IQDual

/-!
# The target is literally the center of the quotient by the largest finite-length ideal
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



open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite Clean.base

def center {S T : Type u} [Ring S] [Ring T] [Algebra k S] [Algebra k T]
    (e : S ≃ₐ[k] T) : Subalgebra.center k S ≃ₐ[k] Subalgebra.center k T :=
  AlgEquiv.ofRingEquiv (f:=Subring.centerCongr e.toRingEquiv)
    (fun t => Subtype.ext (e.commutes t))

namespace Generator
variable (D : Generator k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]

def actualEnd : bimoduleEnd D.target.chart.actions ≃ₐ[k]
    Subalgebra.center k (Clean R ((C R M).A k)) :=
  D.target.chart.endIso.trans (center (Standard.derivedSide k D.locus.generator D.res).symm)

theorem actualEnd_apply (f : bimoduleEnd D.target.chart.actions) (x : Omega k D.target.R) :
    f.val x =
      Omega.left (Standard.derivedSide k D.locus.generator D.res (D.actualEnd f).val) x := by
  let b := Standard.derivedSide k D.locus.generator D.res
  exact (D.target.chart.endIso_apply f x).trans
    (congrArg (fun a : D.target.R => Omega.left a x) (b.apply_symm_apply (D.target.chart.endIso f).val)).symm

#print axioms center
#print axioms actualEnd
#print axioms actualEnd_apply
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

