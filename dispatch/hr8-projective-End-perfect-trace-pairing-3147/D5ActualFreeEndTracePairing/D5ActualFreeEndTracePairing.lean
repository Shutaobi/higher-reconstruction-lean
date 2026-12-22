import HigherReconstruction.D5GeoTrace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Transfer the established matrix trace pairing to End of the
literal free coordinate module, not a new projective chart carrier. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]

def actualFreeEndMatrixEquiv :
    Module.End R (I → R) ≃ₐ[R] Matrix I I R :=
  LinearMap.toMatrixAlgEquiv (Pi.basisFun R I)

def actualFreeEndTracePairing :
    Module.End R (I → R) ≃ₗ[R] Module.Dual R (Module.End R (I → R)) :=
  actualFreeEndMatrixEquiv.toLinearEquiv.trans
    ((Trace.self (I := I) (R := R)).trans actualFreeEndMatrixEquiv.toLinearEquiv.dualMap)

theorem actualFreeEndTracePairing_reads (f g : Module.End R (I → R)) :
    actualFreeEndTracePairing f g =
      Matrix.trace (actualFreeEndMatrixEquiv g * actualFreeEndMatrixEquiv f) :=
  Trace.self_apply _ _

#print axioms actualFreeEndMatrixEquiv
#print axioms actualFreeEndTracePairing
#print axioms actualFreeEndTracePairing_reads
end HigherReconstruction.D5ActualAffine
end
