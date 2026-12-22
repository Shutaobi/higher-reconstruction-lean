import HigherReconstruction.DiagonalActionPhi
import HigherReconstruction.DiagonalActionScalars
import HigherReconstruction.DiagonalActionRestriction

/-!
# The characteristic action on the unit via the actual absolute zigzag

Works with each exact closed lift y of the identity. The formula evaluates
a closed operator on y, then uses the supertrace-pairing augmentation.
No assumption about characteristic maps is used.
-/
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

def characteristic (W : Resolution (diagonalModule hb)) (n : ℤ) :
    HH hb W n →ₗ[k] H (ordinaryK b) n :=
  (onH (unbase b) n).comp (act W (X := ()) (reduceCycle (constantMap k I) (bUnit hb)) n)

def value (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0) : cycles (ordinaryK b) n :=
  onCycles (unbase b) n (reduceCycle (constantMap k I) (sendB hb n (hit hb x y)))

theorem value_actual (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0) (f : End (Coeff k I) I) :
    pairing (value hb x y).val.val f = read k I (x.val.val (y.val.val f)) :=
  send_actual hb x y f

theorem characteristic_action (a : AbsoluteResult hb R U)
    (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0)
    (hy : sendB hb 0 y = bUnit hb) :
    characteristic hb (hochschildResolution hb R U) n
        (a.equiv n (cls (endComplex (embedPotential F)) n x)) =
      cls (ordinaryK b) n (value hb x y) := by
  have h := (dgAlpha hb).restrict_action R U (bUnit hb)
    (a.via.equiv n (cls (endComplex (embedPotential F)) n x))
    (a.equiv n (cls (endComplex (embedPotential F)) n x))
    (a.square n (cls (endComplex (embedPotential F)) n x))
  change onH (unbase b) n (act (hochschildResolution hb R U) (X := ())
    (reduceCycle (constantMap k I) (bUnit hb)) n
    (a.equiv n (cls (endComplex (embedPotential F)) n x))) =
      onH (unbase b) n (cls (flatB b) n (reduceCycle (constantMap k I) (sendB hb n (hit hb x y))))
  apply congrArg (onH (unbase b) n)
  exact h.trans ((congrArg (reduceH (constantMap k I) (B b) n) (completed_action hb R a.via x y hy)).trans
    (reduceH_cls (constantMap k I) (sendB hb n (hit hb x y))))

#print axioms value_actual
#print axioms characteristic_action
end
end HigherReconstruction.DiagonalOrdinary
