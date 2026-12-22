import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictHReadsFin0
import HigherReconstruction.HHBarCharActualNativeDerivedPostSquare

/-! Compare the two actual derived restrictions of rho against
postcomposition of the same strictly restricted operator. The three
auxiliary resolutions are supplied on the exact named modules. -/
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

theorem actualGeometricOriginalRho_restrict_post_fin0
    (R : Resolution (DiagonalComparison.evaluated (embed_split hb)))
    (U : Resolution ((dgAlpha hb).res R.J))
    (V : Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res U.J))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    onH ((envelopeInclusion (incl ad) (incl_inj ad)).derived
        ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))) V) m
      (reduceH (RingHom.id k) (maps
        ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))) U.J) m
        (onH ((dgAlpha hb).derived (DiagonalComparison.evaluated (embed_split hb)) U) m
          (reduceH (constantMap k (Fin n)) (maps (DiagonalComparison.evaluated (embed_split hb)) R.J) m
            (onH (DiagonalComparison.rho (embed_split hb) R) m (cls (endComplex (embedPotential F)) m x))))) =
    onH (postLinear (actualAlgebraicGeometricRestrictedProbe ad hb)
        ((envelopeInclusion (incl ad) (incl_inj ad)).resolved ((dgAlpha hb).resolved R U) V).unit) m
      (cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
        (actualAlgebraicGeometricRestrictedProbe ad hb)) m
          (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)) := by
  let L := DiagonalComparison.evaluated (embed_split hb)
  let α := dgAlpha hb
  let A := α.res L
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let j := (α.resolved R U).unit
  let f := (a.resolved (α.resolved R U) V).unit
  let z := onH (DiagonalComparison.strict (embed_split hb)) m (cls (endComplex (embedPotential F)) m x)
  let z₁ := onH (α.resMaps L L) m (reduceH (constantMap k (Fin n)) (maps L L) m z)
  let z₂ := onH (a.resMaps A A) m (reduceH (RingHom.id k) (maps A A) m z₁)
  have hR : onH (DiagonalComparison.rho (embed_split hb) R) m
      (cls (endComplex (embedPotential F)) m x) = onH (postLinear L R.unit) m z :=
    actualOriginalRho_post_cls_fin0 hb R m x
  have h₁ :
      onH (α.derived L U) m (reduceH (constantMap k (Fin n)) (maps L R.J) m
        (onH (DiagonalComparison.rho (embed_split hb) R) m (cls (endComplex (embedPotential F)) m x))) =
      onH (postLinear A j) m z₁ := by
    rw [hR]
    exact α.actualDerived_post_onH R.unit U m z
  have h₂ : z₂ = cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x) :=
    actualOriginalRestrictedStrict_cls_fin0 ad hb m x
  calc
    _ = onH (a.derived A V) m (reduceH (RingHom.id k) (maps A U.J) m
          (onH (postLinear A j) m z₁)) :=
      congrArg (fun z' => onH (a.derived A V) m (reduceH (RingHom.id k) (maps A U.J) m z')) h₁
    _ = onH (postLinear J f) m z₂ := a.actualDerived_post_onH j V m z₁
    _ = _ := congrArg (onH (postLinear J f) m) h₂

#print axioms actualGeometricOriginalRho_restrict_post_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
