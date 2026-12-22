import HigherReconstruction.HHBarCharBiAlgebraicClass
import HigherReconstruction.HHBarCharBridge

/-! The actual absolute class and characteristic square. This chooses
the same restricted resolution and same unit as the old `bar_class`
existence statement; the new input is that the exact lift descends to
all Hochschild classes. No quasi-isomorphism of this map is asserted. -/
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
open DiagonalBar (markedTest coeval_on_unit)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)
  (W : Resolution (diagonalModule hb))

abbrev algebraicEnvelope := envelopeInclusion (incl ad) (incl_inj ad)

abbrev algebraicRestrictedResolution :
    Resolution ((algebraicEnvelope ad).res W.J) :=
  fieldResolution (enveloped (incl ad) (incl_inj ad)) ((algebraicEnvelope ad).res W.J)

def algebraicToAbsolute (p : ℤ) (x : (source ad).bar.HH p) : HH hb W (p+1) :=
  (algebraicEnvelope ad).sourceClass W (algebraicRestrictedResolution ad hb W)
    (envelopeInclusion_quasi (incl ad) (incl_inj ad) (incl_quasi ad))
    (restrictedAug ad hb) (restrictedAug_quasi ad hb) (algebraicToBimodule ad hb p x)

theorem algebraicToAbsolute_characteristic {p : ℤ} (x : (source ad).bar.HH p) :
    characteristic hb W (p+1) (algebraicToAbsolute ad hb W p x) =
      pointIso ad p ((source ad).bar.chi p x) := by
  obtain ⟨z,rfl⟩ := (source ad).bar.cls_surjective p x
  let a := algebraicEnvelope ad
  let U := algebraicRestrictedResolution ad hb W
  let hα : Quasi a.f := envelopeInclusion_quasi (incl ad) (incl_inj ad) (incl_quasi ad)
  let v := (toTarget ad (markedTest z)).asCycle hb (incl_inj ad)
  let y : cycles ((diagonalModule hb).c ()) 0 := reduceCycle (constantMap k I) (bUnit hb)
  have e := a.sourceClass_eval W U hα (restrictedAug ad hb) (restrictedAug_quasi ad hb)
    v (testUnit ad) y (testUnit_apply ad hb)
  have read : characteristic hb W (p+1)
      (a.sourceClass W U hα (restrictedAug ad hb) (restrictedAug_quasi ad hb)
        (cls (algebraicHomComplex ad hb) (p+1) v)) =
      cls (ordinaryK b) (p+1) (restrictedBarValue hb a v (testUnit ad)) :=
    congrArg (onH (unbase b) (p+1)) e
  rw [algebraicToAbsolute,algebraicToBimodule_cls]
  change characteristic hb W (p+1)
      (a.sourceClass W U hα (restrictedAug ad hb) (restrictedAug_quasi ad hb)
        (cls (algebraicHomComplex ad hb) (p+1) v)) = _
  rw [read,pointIso_cls]
  apply congrArg (cls (ordinaryK b) (p+1))
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (decode k T) (coeval_on_unit z (frame ad).unit)

#print axioms algebraicToAbsolute
#print axioms algebraicToAbsolute_characteristic
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
