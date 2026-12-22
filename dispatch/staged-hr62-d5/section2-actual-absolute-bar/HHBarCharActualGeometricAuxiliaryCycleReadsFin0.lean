import HigherReconstruction.HHBarCharActualGeometricAuxiliaryCycleChainFin0
import HigherReconstruction.HHBarCharActualAuxiliaryPostDerivedReads

/-! These are the fixed-object component equations for the very same
closed endomorphism as it passes through the auxiliary legs. -/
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

theorem actualGeometricAuxCompletedCycle_eval_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m)
    {q t : ℤ} (e : m+q=t)
    (z : ((DiagonalComparison.evaluated (embed_split hb)).c ()).X q) :
    (actualGeometricAuxCompletedCycle_fin0 hb h m x).val.val () q t ⟨e⟩ z =
    ((actualGeometricAuxCompleted_fin0 hb h).unit.atObj ()).app t
      (((DiagonalComparison.strict (embed_split hb)).app m x.val).val () q t ⟨e⟩ z) := by
  let L := DiagonalComparison.evaluated (embed_split hb)
  let R := actualGeometricAuxCompleted_fin0 hb h
  let u := (DiagonalComparison.strict (embed_split hb)).app m x.val
  have he : (DiagonalComparison.rho (embed_split hb) R).app m x.val =
      (postLinear L R.unit).app m u :=
    DiagonalComparison.rho_via_strict (embed_split hb) R x.val
  calc
    _ = ((postLinear L R.unit).app m u).val () q t ⟨e⟩ z :=
      congrArg (fun f : (maps L R.J).X m => f.val () q t ⟨e⟩ z) he
    _ = _ := actualPostLinear_eval R.unit m u () e z

theorem actualGeometricAuxAbsoluteCycle_eval_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m)
    {q t : ℤ} (e : m+q=t)
    (z : (((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))).c ()).X q) :
    (actualGeometricAuxAbsoluteCycle_fin0 hb h m x).val.val () q t ⟨e⟩ z =
    ((actualGeometricAuxAbsolute_fin0 hb h).unit.atObj ()).app t
      ((actualGeometricAuxCompletedCycle_fin0 hb h m x).val.val () q t ⟨e⟩ z) :=
  (dgAlpha hb).actualDerived_fixed_eval (DiagonalComparison.evaluated (embed_split hb))
    (actualGeometricAuxAbsolute_fin0 hb h) m (actualGeometricAuxCompletedCycle_fin0 hb h m x).val e z

theorem actualGeometricAuxEnvelopeCycle_eval_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m)
    {q t : ℤ} (e : m+q=t)
    (z : ((actualAlgebraicGeometricRestrictedProbe ad hb).c ()).X q) :
    (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x).val.val () q t ⟨e⟩ z =
    ((actualGeometricAuxEnvelope_fin0 ad hb h).unit.atObj ()).app t
      ((actualGeometricAuxAbsoluteCycle_fin0 hb h m x).val.val () q t ⟨e⟩ z) :=
  (envelopeInclusion (incl ad) (incl_inj ad)).actualDerived_fixed_eval
    ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
    (actualGeometricAuxEnvelope_fin0 ad hb h) m (actualGeometricAuxAbsoluteCycle_fin0 hb h m x).val e z

#print axioms actualGeometricAuxCompletedCycle_eval_fin0
#print axioms actualGeometricAuxAbsoluteCycle_eval_fin0
#print axioms actualGeometricAuxEnvelopeCycle_eval_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
