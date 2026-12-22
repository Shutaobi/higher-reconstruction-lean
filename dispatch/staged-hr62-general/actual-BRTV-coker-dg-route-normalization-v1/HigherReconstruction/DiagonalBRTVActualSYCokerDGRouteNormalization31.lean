import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVOrdCoker

/-! BRTV §2.49(3), Construction 2.52: expose the application of the
actual dg comparison, in its MF to singularity direction. The H⁰
normalization is on the functor of that same specified dg route, and
uses the actual canonical Σ. No dg route is constructed from H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

abbrev actualSYCokerDGRoute31 (F : P k I) (R : Type u) [CommRing R] [Algebra k R] :=
  Route (ordinary F).model (actualSYReferenceSingularity31 k (R:=R)).model

abbrev actualSYCokerDGRouteNormalization31 (τ : actualSYCokerDGRoute31 k F R) :=
  τ.originalHZeroEquiv31.functor ≅ actualSYReferenceLiteralCokerFunctor31 k s a

def actualSYOrlovOfCokerDGRoute31
    (τ : actualSYCokerDGRoute31 k F R) :
    Orlov s (actualSYReferenceSingularity31 k (R:=R)) (ordinary F) :=
  ⟨fun _ => τ.symm⟩

theorem actualSYCokerDGRoute_carriesEntry31 (τ : actualSYCokerDGRoute31 k F R)
    (η : actualSYCokerDGRouteNormalization31 k s a τ) (Q : Z2.Factor (P k I) F) :
    τ.carries (ULift.up Q) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule (s.entryCok Q)) := by
  apply (τ.carries_iff_originalHZeroObjIso31 _ _).mpr
  exact ⟨η.app ⟨ULift.up Q⟩⟩

theorem actualSYOrlovOfCokerDGRoute_entry31 (τ : actualSYCokerDGRoute31 k F R)
    (η : actualSYCokerDGRouteNormalization31 k s a τ) :
    (actualSYOrlovOfCokerDGRoute31 k s τ).Entry := by
  intro b Q
  exact actualSYCokerDGRoute_carriesEntry31 k s a τ η Q

theorem actualSYOrlovOfCokerDGRoute_coker31 (τ : actualSYCokerDGRoute31 k F R)
    (η : actualSYCokerDGRouteNormalization31 k s a τ) :
    (actualSYOrlovOfCokerDGRoute31 k s τ).Coker :=
  (actualSYOrlovOfCokerDGRoute31 k s τ).by_entry
    (actualSYOrlovOfCokerDGRoute_entry31 k s a τ η)

#print axioms actualSYOrlovOfCokerDGRoute31
#print axioms actualSYCokerDGRoute_carriesEntry31
#print axioms actualSYOrlovOfCokerDGRoute_entry31
#print axioms actualSYOrlovOfCokerDGRoute_coker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
