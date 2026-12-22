import HigherReconstruction.HHBarCharActualGeometricConeFirstCellFin0
import HigherReconstruction.HHBarCharActualGeometricOriginalUnitReads

/-! At the actual fixed object, the same p_geo detects the equality of
the degree-zero unit classes. The lift comes from the original first-cell
primitive and is not required to equal the old strict unit on cochains. -/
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

private theorem fixedUnit_cls_of_solution {Λ : Type u} [CommRing Λ]
    {Q : DiagonalRight.Source.{u,v,0} Λ} {P M N : ModuleR Q} {X : Q.Obj} {q : ℤ}
    {r : Natural P N} {a : Natural M N} (s : Solution r a)
    (ha : Quasi (a.atObj X)) (e : cycles (P.c X) q) (y : cycles (M.c X) q)
    (hy : (a.atObj X).app q y.val = (r.atObj X).app q e.val) :
    cls (M.c X) q (onCycles (s.lift.atObj X) q e) = cls (M.c X) q y := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, q=m+1 := ⟨q-1,by omega⟩
  apply (onH_bij (a.atObj X) ha (m+1)).1
  rw [onH_cls, onH_cls]
  symm
  apply (DiagonalClasses.cls_eq _ _).mpr
  rw [DiagonalEnriched.boundary_at]
  refine ⟨s.H X m e.val, ?_⟩
  change (N.c X).d m (s.H X m e.val) =
    (a.atObj X).app (m+1) y.val - (a.atObj X).app (m+1) ((s.lift.atObj X).app (m+1) e.val)
  have h :
      (r.atObj X).app (m+1) e.val - (a.atObj X).app (m+1) ((s.lift.atObj X).app (m+1) e.val) =
        (N.c X).d m (s.H X m e.val) + s.H X (m+1) ((P.c X).d (m+1) e.val) :=
    s.eqn X m e.val
  rw [show (P.c X).d (m+1) e.val = 0 from e.property, map_zero, add_zero] at h
  exact h.symm.trans (by rw [hy])

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

abbrev actualAlgebraicGeometricFixedComplex :=
  (((envelopeInclusion (incl ad) (incl_inj ad)).res
    ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))).c ())

def actualAlgebraicGeometricSectionSolution_fin0 :
    Solution (restrictedAug ad hb) (actualAlgebraicGeometricAug ad hb) :=
  let v := actualAlgebraicGeometricFirstCell_primitive_fin0 ad hb
  Solution.ofNull (r := restrictedAug ad hb) (p := actualAlgebraicGeometricAug ad hb)
    v.choose v.choose_spec

def actualAlgebraicGeometricSectionTestUnit_fin0 :
    cycles (actualAlgebraicGeometricFixedComplex ad hb) 0 :=
  onCycles ((actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift.atObj ())
    0 (testUnit ad)

theorem actualAlgebraicGeometricSectionTestUnit_cls_fin0
    (y : cycles (actualAlgebraicGeometricFixedComplex ad hb) 0)
    (hy : ((actualAlgebraicGeometricAug ad hb).atObj ()).app 0 y.val =
      ((restrictedAug ad hb).atObj ()).app 0 (testUnit ad).val) :
    cls (actualAlgebraicGeometricFixedComplex ad hb) 0
      (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb) =
      cls (actualAlgebraicGeometricFixedComplex ad hb) 0 y :=
  fixedUnit_cls_of_solution (actualAlgebraicGeometricSectionSolution_fin0 ad hb)
    ((actualAlgebraicGeometricAug_quasi ad hb) ()) (testUnit ad) y hy

theorem actualAlgebraicGeometricSectionTestUnit_old_fin0 :
    ∃ y : cycles (actualAlgebraicGeometricFixedComplex ad hb) 0,
      ((actualAlgebraicGeometricAug ad hb).atObj ()).app 0 y.val =
        ((restrictedAug ad hb).atObj ()).app 0 (testUnit ad).val ∧
      cls (actualAlgebraicGeometricFixedComplex ad hb) 0
        (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb) =
        cls (actualAlgebraicGeometricFixedComplex ad hb) 0 y := by
  obtain ⟨y, hy⟩ := actualAlgebraicGeometricAug_lifts_original_testUnit ad hb
  exact ⟨y, hy, actualAlgebraicGeometricSectionTestUnit_cls_fin0 ad hb y hy⟩

#print axioms actualAlgebraicGeometricSectionTestUnit_cls_fin0
#print axioms actualAlgebraicGeometricSectionTestUnit_old_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
