import HigherReconstruction.DiagonalKunnethProof
import HigherReconstruction.DiagonalAbsoluteKoszul

/-! # No Künneth hypothesis remains in the absolute enveloping comparison -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalForms

omit [CharZero k] in
theorem absoluteEnvelope_quasi (h : Nonlinear (embedPotential F)) :
    Quasi (dgAlpha hb).f :=
  dgAlpha_quasi hb h (fieldKunneth k)

variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
variable [DecidableEq I]

def absoluteKoszulField (h : Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    (extH : RHomHocolim (L (embed_split hb)))
    (extR : RHomRestriction.{u,max u v,max u v} (constantMap k I)) :
    KoszulResult hb R U :=
  absoluteKoszul hb R U h extY extH (fieldKunneth k) extR

#print axioms absoluteEnvelope_quasi
#print axioms absoluteKoszulField
#check absoluteKoszulField
end
end HigherReconstruction.DiagonalOrdinary
