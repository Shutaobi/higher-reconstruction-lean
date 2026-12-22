import HigherReconstruction.HHBarCharAbsoluteClassSource
import HigherReconstruction.HHBarCharActualNativeAbsoluteClassGeomRoute
import HigherReconstruction.HHBarCharActualGeometricOriginalRhoRestrictPostFin0

/-! Read the existing absolute class of the same strict operator into
the same W as the original bar comparison. Before the true p_geo at
the class level agrees with the postimage of that strict restriction. -/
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

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

/-- The actual endpoint depends on W alone. Elaborate the two maps at
that endpoint before composing the comparison. -/
abbrev actualOriginalSameWRestrictedClass_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ) :=
  H (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
    (algebraicRestrictedResolution ad hb W).J) m

def actualOriginalBeforeAugmentClass_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ) (z : HH hb W m) :
    actualOriginalSameWRestrictedClass_fin0 ad hb W m :=
  let a := algebraicEnvelope ad
  let V := algebraicRestrictedResolution ad hb W
  let v : H (maps (diagonalModule hb) W.J) m :=
    onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m z
  let w : H (maps (a.res (diagonalModule hb)) V.J) m :=
    onH (a.derived (diagonalModule hb) V) m
      (reduceH (RingHom.id k) (maps (diagonalModule hb) W.J) m v)
  onH (before (actualAlgebraicGeometricAug ad hb) V.J) m w

def actualOriginalAugmentPostClass_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalSameWRestrictedClass_fin0 ad hb W m :=
  let a := algebraicEnvelope ad
  let V := algebraicRestrictedResolution ad hb W
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let q : Natural J V.J := (a.resolved W V).unit.comp (actualAlgebraicGeometricAug ad hb)
  let u : H (maps J J) m := cls (maps J J) m
    (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)
  onH (postLinear J q) m u

theorem actualOriginalGeometric_beforeAugment_resolved_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalBeforeAugmentClass_fin0 ad hb (hochschildResolution hb R U) m
      (A.equiv m (cls (endComplex (embedPotential F)) m x)) =
    actualOriginalAugmentPostClass_fin0 ad hb (hochschildResolution hb R U) m x := by
  let α := dgAlpha hb
  let L := DiagonalComparison.evaluated (embed_split hb)
  let W := hochschildResolution hb R U
  let a := algebraicEnvelope ad
  let V := algebraicRestrictedResolution ad hb W
  let RA := DiagonalOrdinary.resolved hb R
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let c : HH hb W m := A.equiv m (cls (endComplex (embedPotential F)) m x)
  let i := α.resNat (augment hb)
  let v : H (maps (diagonalModule hb) W.J) m := onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m c
  have hu :
      (a.resolved (α.resolved RA U) V).unit =
        (a.resolved W V).unit.comp (actualAlgebraicGeometricAug ad hb) := rfl
  calc
    _ = onH (a.derived (α.res L) V) m
          (reduceH (RingHom.id k) (maps (α.res L) W.J) m (onH (before i W.J) m v)) :=
      a.actualDerived_before_onH i V m v
    _ = onH (a.derived (α.res L) V) m
        (reduceH (RingHom.id k) (maps (α.res L) W.J) m
          (onH (α.derived L U) m
            (reduceH (constantMap k (Fin n)) (maps L R.J) m
              (onH (rho (embed_split hb) RA) m (cls (endComplex (embedPotential F)) m x))))) :=
      congrArg (fun z => onH (a.derived (α.res L) V) m
        (reduceH (RingHom.id k) (maps (α.res L) W.J) m z))
        (actualAbsoluteClass_derived_geometric_route hb R U A m (cls (endComplex (embedPotential F)) m x))
    _ = onH (postLinear J (a.resolved (α.resolved RA U) V).unit) m
        (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)) :=
      actualGeometricOriginalRho_restrict_post_fin0 ad hb RA U V m x
    _ = actualOriginalAugmentPostClass_fin0 ad hb W m x :=
      congrArg (fun j : Natural J V.J => onH (postLinear J j) m
        (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x))) hu

#print axioms actualOriginalGeometric_beforeAugment_resolved_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
