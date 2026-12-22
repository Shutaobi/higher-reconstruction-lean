import HigherReconstruction.DiagonalActionAbsolute
import HigherReconstruction.DiagonalAbsoluteKoszul

/-! # Evaluation of actual corrected Koszul cycles through the absolute comparison -/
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
open DiagonalAction
variable {n : ℤ}

variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))

theorem characteristic_koszul [DecidableEq I] (a : KoszulResult hb R U)
    (x : cycles (DiagonalForms.complex F) n)
    (y : cycles ((probeH hb).c ()) 0)
    (hy : sendB hb 0 y = bUnit hb) :
    characteristic hb (hochschildResolution hb R U) n
        (a.equiv n (cls (DiagonalForms.complex F) n x)) =
      cls (ordinaryK b) n (value hb (DiagonalForms.lifted F x) y) := by
  rw [a.formula]
  exact characteristic_action hb R U a.via _ y hy

#print axioms characteristic_koszul
end
end HigherReconstruction.DiagonalOrdinary
