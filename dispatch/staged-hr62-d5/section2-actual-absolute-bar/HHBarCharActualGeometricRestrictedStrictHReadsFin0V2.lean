import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictCycle
import HigherReconstruction.HHBarCharActualAuxiliaryPostDerivedReads

/-! The class of the exact doubly restricted strict cycle and the
cohomological read of rho as postcomposition of that same operator. -/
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

theorem actualOriginalRestrictedStrict_cls_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    onH ((envelopeInclusion (incl ad) (incl_inj ad)).resMaps
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))) m
      (reduceH (RingHom.id k) (maps
        ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
        ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))) m
        (onH ((dgAlpha hb).resMaps (DiagonalComparison.evaluated (embed_split hb))
          (DiagonalComparison.evaluated (embed_split hb))) m
          (reduceH (constantMap k (Fin n)) (maps (DiagonalComparison.evaluated (embed_split hb))
            (DiagonalComparison.evaluated (embed_split hb))) m
            (onH (DiagonalComparison.strict (embed_split hb)) m
              (cls (endComplex (embedPotential F)) m x))))) =
    cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m
        (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x) := by
  simp only [onH_cls,reduceH_cls,actualAlgebraicGeometricRestrictedStrictCycle]

theorem actualOriginalRho_post_cls_fin0
    (R : Resolution (DiagonalComparison.evaluated (embed_split hb))) (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    onH (DiagonalComparison.rho (embed_split hb) R) m (cls (endComplex (embedPotential F)) m x) =
    onH (postLinear (DiagonalComparison.evaluated (embed_split hb)) R.unit) m
      (onH (DiagonalComparison.strict (embed_split hb)) m
        (cls (endComplex (embedPotential F)) m x)) := by
  let L := DiagonalComparison.evaluated (embed_split hb)
  let s := DiagonalComparison.strict (embed_split hb)
  let f := postLinear L R.unit
  calc
    _ = cls (maps L R.J) m (onCycles (DiagonalComparison.rho (embed_split hb) R) m x) :=
      onH_cls _ _
    _ = cls (maps L R.J) m (onCycles f m (onCycles s m x)) :=
      congrArg (cls (maps L R.J) m)
        (Subtype.ext (DiagonalComparison.rho_via_strict (embed_split hb) R x.val))
    _ = _ := rfl

#print axioms actualOriginalRestrictedStrict_cls_fin0
#print axioms actualOriginalRho_post_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
