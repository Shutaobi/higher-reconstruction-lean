import HigherReconstruction.HHBarCharActualGeometricOriginalFixedUnitEvalFin0
import HigherReconstruction.HHBarCharActualGeometricOriginalUnitReads
import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictSendB
import HigherReconstruction.DiagonalActionAbsolute

/-! Undo just the identity scalar restriction on the exact original
diagonal target, then apply its frozen unbase map. This reads values
but neither chooses nor asserts a strict geometric representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap

universe u v

private theorem identityReduceH_undo_cls {K : Type u} [Field K]
    {D : Cochain.{u,v} K} (m : ℤ)
    (z : cycles (DiagonalTensor.forget (RingHom.id K) D) m) :
    (reduceH (RingHom.id K) D m).symm
      (cls (DiagonalTensor.forget (RingHom.id K) D) m z) =
    cls D m (Morphism.forgetCycle (RingHom.id K) D z) := by
  apply (reduceH (RingHom.id K) D m).injective
  rw [AddEquiv.apply_symm_apply]
  exact (reduceH_cls (RingHom.id K) (Morphism.forgetCycle (RingHom.id K) D z)).symm

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

def actualAlgebraicOriginalTarget_unbaseH_fin0 (m : ℤ) :
    DiagonalClasses.H ((algebraicBarTarget ad hb).c ()) m →
      DiagonalClasses.H (ordinaryK b) m :=
  fun z => onH (unbase b) m ((reduceH (RingHom.id k) ((diagonalModule hb).c ()) m).symm z)

theorem actualAlgebraicOriginalTarget_unbaseH_cls_fin0 (m : ℤ)
    (z : cycles ((algebraicBarTarget ad hb).c ()) m) :
    actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb m
      (cls ((algebraicBarTarget ad hb).c ()) m z) =
    cls (ordinaryK b) m (onCycles (unbase b) m
      (Morphism.forgetCycle (RingHom.id k) ((diagonalModule hb).c ()) z)) := by
  let D := (diagonalModule hb).c ()
  let y := Morphism.forgetCycle (RingHom.id k) D z
  have he : (reduceH (RingHom.id k) D m).symm
      (cls ((algebraicBarTarget ad hb).c ()) m z) = cls D m y :=
    identityReduceH_undo_cls (D := D) m z
  calc
    _ = onH (unbase b) m (cls D m y) := congrArg (onH (unbase b) m) he
    _ = _ := onH_cls (unbase b) y

theorem actualAlgebraicOriginalTarget_unbaseH_barEval_fin0 (p : ℤ)
    (z : (source ad).bar.cycles p) :
    actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1)
      (onH (actualAlgebraicBarFixedUnitEval ad hb) (p+1)
        (cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z))) =
    pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) := by
  let f := actualAlgebraicBarFixedUnitEval ad hb
  let u := algebraicCycleMap ad hb p z
  let v : cycles ((algebraicBarTarget ad hb).c ()) (p+1) := onCycles f (p+1) u
  have he : onH f (p+1) (cls (algebraicHomComplex ad hb) (p+1) u) =
      cls ((algebraicBarTarget ad hb).c ()) (p+1) v := onH_cls f u
  calc
    _ = actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1)
        (cls ((algebraicBarTarget ad hb).c ()) (p+1) v) :=
      congrArg (actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1)) he
    _ = cls (ordinaryK b) (p+1) (onCycles (unbase b) (p+1)
        (Morphism.forgetCycle (RingHom.id k) ((diagonalModule hb).c ()) v)) :=
      actualAlgebraicOriginalTarget_unbaseH_cls_fin0 ad hb (p+1) v
    _ = _ := actualAlgebraicBarFixedUnit_point_cls ad hb p z

theorem actualAlgebraicOriginalTarget_unbaseH_strictEval_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) (y : cycles ((probeH hb).c ()) 0) :
    actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb m
      (cls ((algebraicBarTarget ad hb).c ()) m
        (actualAlgebraicGeometricRestrictedOriginalValue ad hb m x y)) =
    cls (ordinaryK b) m (DiagonalOrdinary.value hb x y) :=
  actualAlgebraicOriginalTarget_unbaseH_cls_fin0 ad hb m
    (actualAlgebraicGeometricRestrictedOriginalValue ad hb m x y)

#print axioms actualAlgebraicOriginalTarget_unbaseH_cls_fin0
#print axioms actualAlgebraicOriginalTarget_unbaseH_barEval_fin0
#print axioms actualAlgebraicOriginalTarget_unbaseH_strictEval_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
