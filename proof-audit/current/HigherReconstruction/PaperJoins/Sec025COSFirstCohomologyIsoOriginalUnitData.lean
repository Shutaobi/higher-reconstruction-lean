import HigherReconstruction.PaperJoins.Sec025COSUnitDataFromSingleExternalBarMap

/-! Specialize the homological conclusion of COS Prop. 3.5 itself:
bijectivity on genuine cohomology of its length-one component. No separate
quasi witnesses, lifts or choices of primitives are input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched DiagonalClasses
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A} {C : Category.{0,0,1} k} {objects : O → C.Obj}

variable (D : Grid C objects) (W : Objectwise H g u m)
  (rho : PhysicalPositiveRho21 k H D.inc) (gr : actualCOSPhysicalDegreeZero21 D g rho)
  (chain : ∀ i j, (rho i j).comp (actualPositiveSignedBar21 H g m i j) =
    (actualPositiveSignedBar21 D.inc D.g D.raw i j).comp (rho i j))
  (coal : ∀ i j, (actualCOSColoredCoproduct21 k D.inc i j).comp (rho i j) =
    (actualCOSColoredCutMap21 H D.inc rho i j).comp (actualCOSColoredCoproduct21 k H i j))

/-- Actual closed representative of the class of the given map's first
component. Closedness is a consequence of the original bar chain equation
and minimal source, rather than an extra assumption about a representative. -/
def originalCOS_physicalUnaryCycles21 (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n →ₗ[k] cycles (C.dg.hom (objects j) (objects i)) n := by
  let f := actualCOS_directPhysicalRows21 D g rho
  have rows : Rows H g m D.raw (encode D f) := by
    apply (rows_neg_iff (H:=H) (g:=g) (m:=m) (n:=D.raw) (F:=encode D f)).mp
    intro a b w p ne
    have e := congrArg (fun y : Words k D.Key => corestrict y)
      (actualCOS_dg_from_one_graded_physical_map21 D W rho gr chain coal p ne)
    change (corestrict.comp (expand (encode D f))) (insertionBar g (-m) (word w)) =
      (corestrict.comp (insertionBar D.g (-D.raw))) (expand (encode D f) (word w)) at e
    simpa only [BarVariation.corestrict_expand,BarNormalizedDefect.corestrict_insertion] using e
  refine (originalCOS_physicalUnaryApp21 D g rho i j n).codRestrict (cycles (C.dg.hom (objects j) (objects i)) n) ?_
  intro x
  show (C.dg.hom (objects j) (objects i)).d n (originalCOS_physicalUnaryApp21 D g rho i j n x) = 0
  rw [← originalCOS_physicalFirstMap_eq21 D rho gr i j n x]
  exact first_closed D f W rows i j n x

/-- Only homwise homology hypothesis here is bijectivity on ordinary
classes of the literal first component of rho. Since the source has zero
differential, its classes are its homogeneous vectors. -/
def originalCOS_unitData_from_physical_cohom_iso21
    (unit : ∀ i, originalCOS_physicalUnaryApp21 D g rho i i 0
      (unitCell _ (W.corner_unit i) (W.corner_unit_degree i)) = C.dg.id (objects i))
    (higher : ∀ (w : List A) (i j : O) (p : H.Path i j w) (ne : w ≠ []),
      (∃ x, u x ∈ w) → w.length ≠ 1 →
      corestrict (originalPositiveIntoWords21 k D.inc i j (rho i j (Finsupp.single ⟨w,p,ne⟩ 1))) = 0)
    (hρ : ∀ (i j : O) (n : ℤ), Function.Bijective
      ((cls (C.dg.hom (objects j) (objects i)) n).comp
        (originalCOS_physicalUnaryCycles21 D W rho gr chain coal i j n))) :
    UnitData D W := by
  apply originalCOS_unitData_from_single_bar_map21 D W rho gr chain coal unit higher
  · intro i j n y hy
    have q := fromCycles_quasi (originalCOS_physicalUnaryCycles21 D W rho gr chain coal i j) (hρ i j)
    obtain ⟨x,_,z,e⟩ := q.lift n y hy
    exact ⟨x,z,e⟩
  · intro i j n x hx
    have q := fromCycles_quasi (originalCOS_physicalUnaryCycles21 D W rho gr chain coal i j) (hρ i j)
    obtain ⟨a,e⟩ := q.detect n x rfl hx
    exact e.symm

#print axioms originalCOS_physicalUnaryCycles21
#print axioms originalCOS_unitData_from_physical_cohom_iso21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
