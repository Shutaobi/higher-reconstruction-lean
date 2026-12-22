import HigherReconstruction.DiagonalKunnethAbsolute
import HigherReconstruction.DiagonalAbsoluteTelescope
import HigherReconstruction.DiagonalRHomRestriction

/-! # The absolute comparison with only the thick-generator theorem remaining -/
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


variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
variable [DecidableEq I]

def absoluteKoszulRestriction (h : Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    :
    KoszulResult hb R U :=
  absoluteKoszulTelescope hb R U h extY (rhomRestriction _)

#print axioms absoluteKoszulRestriction
#check absoluteKoszulRestriction
end
end HigherReconstruction.DiagonalOrdinary
