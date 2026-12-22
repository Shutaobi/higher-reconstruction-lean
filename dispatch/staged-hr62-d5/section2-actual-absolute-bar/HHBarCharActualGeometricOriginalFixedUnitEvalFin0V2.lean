import HigherReconstruction.HHBarCharActualGeometricOriginalCycleLiftFin0
import HigherReconstruction.DiagonalSourceResolution

/-! The geometric cocycle transported by the literal augmentation has
the same evaluation on the original degree-zero bar unit. -/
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

private theorem fixedUnit_transport_of_post_cls {Λ : Type u} [CommRing Λ]
    {Q : DiagonalRight.Source.{u,v,0} Λ} {P M N : ModuleR Q} {X : Q.Obj}
    {m : ℤ} (a : Natural M N) (e : cycles (P.c X) 0)
    {x : DiagonalClasses.H (maps P M) m} {y : DiagonalClasses.H (maps P N) m}
    (h : onH (postLinear P a) m x = y) :
    onH (a.atObj X) m (onH (DiagonalAction.test M (M := P) (X := X) e) m x) =
      onH (DiagonalAction.test N (M := P) (X := X) e) m y := by
  rw [← DiagonalAction.test_post a e x, h]

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

abbrev actualAlgebraicGeometricFixedUnitEval :=
  DiagonalAction.test
    ((envelopeInclusion (incl ad) (incl_inj ad)).res
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))))
    (M := actualAlgebraicGeometricBar ad) (X := ()) (testUnit ad)

abbrev actualAlgebraicBarFixedUnitEval :=
  DiagonalAction.test (algebraicBarTarget ad hb)
    (M := actualAlgebraicGeometricBar ad) (X := ()) (testUnit ad)

theorem actualAlgebraicGeometricCycle_post_cls_fin0 (p : ℤ)
    (z : (source ad).bar.cycles p)
    (w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c : (algebraicHomComplex ad hb).X p)
    (h : (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
      (algebraicHomComplex ad hb).d p c = (algebraicCycleMap ad hb p z).val) :
    onH (actualAlgebraicGeometricPost ad hb) (p+1)
      (cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w) =
      cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) := by
  rw [onH_cls]
  symm
  apply (DiagonalClasses.cls_eq _ _).mpr
  rw [DiagonalEnriched.boundary_at]
  refine ⟨c, ?_⟩
  change (algebraicHomComplex ad hb).d p c =
    (algebraicCycleMap ad hb p z).val - (actualAlgebraicGeometricPost ad hb).app (p+1) w.val
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

theorem actualAlgebraicGeometricCycle_fixedUnit_fin0 (p : ℤ)
    (z : (source ad).bar.cycles p)
    (w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c : (algebraicHomComplex ad hb).X p)
    (h : (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
      (algebraicHomComplex ad hb).d p c = (algebraicCycleMap ad hb p z).val) :
    onH ((actualAlgebraicGeometricAug ad hb).atObj ()) (p+1)
      (onH (actualAlgebraicGeometricFixedUnitEval ad hb) (p+1)
        (cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w)) =
    onH (actualAlgebraicBarFixedUnitEval ad hb) (p+1)
      (cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z)) := by
  exact fixedUnit_transport_of_post_cls (P := actualAlgebraicGeometricBar ad) (X := ())
    (actualAlgebraicGeometricAug ad hb) (testUnit ad)
    (actualAlgebraicGeometricCycle_post_cls_fin0 ad hb p z w c h)

#print axioms actualAlgebraicGeometricCycle_post_cls_fin0
#print axioms actualAlgebraicGeometricCycle_fixedUnit_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
