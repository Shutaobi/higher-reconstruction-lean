import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnarySideConditions21

/-! The actual objectwise units in the fixed selected SDR. The raw and
cohomology markers are the original chosen basis labels at the same i.
Only these marked degeneracies, not a global unit of the mixed matrix
algebra, are used by strict transfer. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualProjectionUnit21 (i : Slot.{0}) :
    selectedUnitSDRUnary21 S C (Finsupp.single (one S i) 1) =
      Finsupp.single (S.unitLabel i) 1 := by
  have p : C.proj i i 0 (D.dg.id (S.labels.obj i)) = D.dg.ident (S.labels.obj i) := by
    rw [← C.unit i, C.pi]
  rw [← one_at S i, selectedUnitSDRUnary_at21, p, S.unit_at]

theorem selectedLHActualInclusionUnit21 (i : Slot.{0}) :
    selectedLHCohomologyInclusionUnary21 S C (Finsupp.single (S.unitLabel i) 1) =
      Finsupp.single (one S i) 1 := by
  rw [← S.unit_at i, selectedLHCohomologyInclusionUnary_at21, C.unit i, one_at]

theorem selectedLHActualHomotopyUnitRow21 (i : Slot.{0}) :
    selectedLHHomotopyRows21 S C [one S i] = 0 := by
  have read (m : ℤ) (e : m = 0) :
      encode S i i m (C.inc i i m (e.symm ▸ D.dg.ident (S.labels.obj i))) =
        Finsupp.single (one S i) 1 := by
    subst m
    rw [C.unit i, one_at]
  have e : (-1 : ℤ) + 1 = 0 := neg_add_cancel 1
  let x : S.space i i ((-1 : ℤ)+1) := e.symm ▸ D.dg.ident (S.labels.obj i)
  have u : encode S i i ((-1 : ℤ)+1) (C.inc i i ((-1 : ℤ)+1) x) =
      Finsupp.single (one S i) 1 := read _ e
  have h := selectedLHHomotopyUnary_at21 S C i i (-1) (C.inc i i ((-1 : ℤ)+1) x)
  rw [u, unary_single, C.hi i i (-1) x, ← linear_apply, map_zero] at h
  exact h

theorem selectedLHActualProjectorUnitRow21 (i : Slot.{0}) :
    selectedLHProjectorRows21 S C [one S i] = Finsupp.single (one S i) 1 := by
  have e := LinearMap.congr_fun (selectedLHNativeUnaryIP21 S C)
    (Finsupp.single (one S i) 1)
  rw [LinearMap.comp_apply, selectedLHActualProjectionUnit21, selectedLHActualInclusionUnit21,
    unary_single] at e
  exact e.symm

theorem selectedLHActualProjectionDegenerate21 (i : Slot.{0}) {x : Words k (Letter S)}
    (hx : x ∈ Degenerate k (one S i)) :
    selectedLHTensorProjection21 S C x ∈ Degenerate k (S.unitLabel i) :=
  diagonal_preserves_degenerate (selectedUnitSDRUnary21 S C)
    (selectedLHActualProjectionUnit21 S C i) hx

theorem selectedLHActualInclusionDegenerate21 (i : Slot.{0}) {x : Words k S.labels.Label}
    (hx : x ∈ Degenerate k (S.unitLabel i)) :
    selectedLHTensorInclusion21 S C x ∈ Degenerate k (one S i) :=
  diagonal_preserves_degenerate (selectedLHCohomologyInclusionUnary21 S C)
    (selectedLHActualInclusionUnit21 S C i) hx

#print axioms selectedLHActualProjectionUnit21
#print axioms selectedLHActualInclusionUnit21
#print axioms selectedLHActualHomotopyUnitRow21
#print axioms selectedLHActualProjectorUnitRow21
#print axioms selectedLHActualProjectionDegenerate21
#print axioms selectedLHActualInclusionDegenerate21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
