import HigherReconstruction.HHBarCharAbsoluteClassSource
import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictCycle
import HigherReconstruction.HHBarCharActualNativeDerivedBeforeSquare

/-! Move the genuine geometric augment through the envelope restriction at
fixed W before exposing either comparison resolution or strict cycle. -/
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


/-- Intermediate source of the original augment, before restricting to the
same algebraic envelope. -/
abbrev actualOriginalBeforeAugmentInputH_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ) :=
  H (maps ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))) W.J) m

def actualOriginalBeforeAugmentInput_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ) (z : HH hb W m) :
    actualOriginalBeforeAugmentInputH_fin0 hb W m :=
  onH (before ((dgAlpha hb).resNat (DiagonalOrdinary.augment hb)) W.J) m
    (onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m z)

def actualOriginalBeforeAugmentMiddle_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ)
    (v : actualOriginalBeforeAugmentInputH_fin0 hb W m) :
    actualOriginalSameWRestrictedClass_fin0 ad hb W m :=
  let a := algebraicEnvelope ad
  let V := algebraicRestrictedResolution ad hb W
  let M := (dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))
  onH (a.derived M V) m (reduceH (RingHom.id k) (maps M W.J) m v)

/-- The original augment can be moved across exactly the second restriction.
Neither a comparison resolution R nor a strict representative is used here. -/
theorem actualOriginalBeforeAugmentClass_restrict_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ) (z : HH hb W m) :
    actualOriginalBeforeAugmentClass_fin0 ad hb W m z =
      actualOriginalBeforeAugmentMiddle_fin0 ad hb W m
        (actualOriginalBeforeAugmentInput_fin0 hb W m z) := by
  unfold actualOriginalBeforeAugmentClass_fin0
    actualOriginalBeforeAugmentMiddle_fin0 actualOriginalBeforeAugmentInput_fin0
  exact (algebraicEnvelope ad).actualDerived_before_onH
    (M₀ := (dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
    (M₁ := diagonalModule hb) (J := W.J)
    ((dgAlpha hb).resNat (DiagonalOrdinary.augment hb))
    (algebraicRestrictedResolution ad hb W) m
    (onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m z)

#print axioms actualOriginalBeforeAugmentClass_restrict_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
