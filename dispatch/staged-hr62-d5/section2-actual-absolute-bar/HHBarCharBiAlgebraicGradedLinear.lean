import HigherReconstruction.HHBarCharBiAlgebraicMap
import HigherReconstruction.HHBarCharBiCochainLinearity

/-! Descent from the literal algebraic Hochschild cochains to the
cohomology of the same restricted bimodule maps. In particular the
existing cocycle-by-cocycle lift now respects Hochschild boundaries. -/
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
open DiagonalBar (markedTest algebraicCoeval algebraicCoeval_add algebraicCoeval_smul)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)

abbrev algebraicHomComplex := maps (algebraicBarSource ad) (algebraicBarTarget ad hb)

def algebraicCochainLinear (p : ℤ) :
    forms k (g (k:=k) (T:=T)) p →ₗ[k] (algebraicHomComplex ad hb).X (p+1) where
  toFun z := algebraicMap ad hb (show HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z.val from z.property)
  map_add' x y := by
    apply graded_ext
    intro X q t e v
    cases X
    apply Subtype.ext
    change decode k T (algebraicCoeval (source ad) p (x.val+y.val) v.val) =
      decode k T (algebraicCoeval (source ad) p x.val v.val) +
      decode k T (algebraicCoeval (source ad) p y.val v.val)
    rw [algebraicCoeval_add (source ad) p x.val y.val v.property.1,map_add]
  map_smul' r x := by
    apply graded_ext
    intro X q t e v
    cases X
    apply Subtype.ext
    change decode k T (algebraicCoeval (source ad) p (r • x.val) v.val) =
      baseSpec (constantMap k I r) • decode k T (algebraicCoeval (source ad) p x.val v.val)
    rw [algebraicCoeval_smul (source ad) p r x.val v.property.1,map_smul,baseSpec_k]
    rfl

#print axioms algebraicCochainLinear
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
