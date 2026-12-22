import HigherReconstruction.DiagonalActionUnit
import HigherReconstruction.DiagonalActionPostcompose

/-! # The completed-envelope action on the diagonal unit -/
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

theorem completed_action (a : Multiplicative (embed_split hb) (resolved hb R))
    (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0)
    (hy : sendB hb 0 y = bUnit hb) :
    act R (X := ()) (bUnit hb) n (a.equiv n (cls (endComplex (embedPotential F)) n x)) =
      cls (B b) n (sendB hb n (hit hb x y)) := by
  rw [← hy]
  exact act_via R (augment hb) (X := ()) y (onCycles (strict (embed_split hb)) n x)
    (a.equiv n (cls (endComplex (embedPotential F)) n x))
    (onCycles (rho (embed_split hb) (resolved hb R)) n x)
    (a.realizes n (cls (endComplex (embedPotential F)) n x))
    (rho_via_strict (embed_split hb) (resolved hb R) x.val)

#print axioms completed_action
end
end HigherReconstruction.DiagonalOrdinary
