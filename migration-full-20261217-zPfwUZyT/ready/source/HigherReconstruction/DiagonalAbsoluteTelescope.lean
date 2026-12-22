import HigherReconstruction.DiagonalKunnethAbsolute
import HigherReconstruction.DiagonalRHomHocolim

/-! # The absolute comparison with the telescope and field inputs discharged -/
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

def absoluteKoszulTelescope (h : Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    (extR : RHomRestriction.{u,max u v,max u v} (constantMap k I)) :
    KoszulResult hb R U :=
  absoluteKoszulField hb R U h extY (rhomHocolim _) extR

#print axioms absoluteKoszulTelescope
#check absoluteKoszulTelescope
end
end HigherReconstruction.DiagonalOrdinary
