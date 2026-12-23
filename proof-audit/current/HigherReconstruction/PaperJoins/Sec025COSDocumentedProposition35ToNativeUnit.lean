import HigherReconstruction.PaperJoins.Sec025COSOriginalUniversalRowsCanonicalQ
import HigherReconstruction.PaperJoins.Sec025COSIndependentNormalizedDegreeEta
import HigherReconstruction.PaperJoins.Sec025COSIndependentExternalDifferential
import HigherReconstruction.PaperJoins.Sec025COSActualF1IndependentFiltration

/-! COS Proposition 3.5 in representative form on the independent presentation
of U(A). Transport to the same named native differential, original source
and one-block functor. No native quasi-isomorphism is an input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched DiagonalClasses
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private abbrev literaturePiece39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :=
  (actualCOSOuterIntegerSlice39 k H g i j n).map (actualCOSRelationSpan39 W i j).mkQ

/-- External theorem input, NOT native Quasi. On the two prescribed
objects, the fixed single-letter inclusion into the documented quotient
is bijective on cohomology. Since the input category is minimal, its
source cycles are all elements and its only source boundary is zero. -/
def DocumentedSingletonCohomologyIso39 (W : Objectwise H g u m) : Prop :=
  ∀ (i j : O) (n : ℤ),
    (∀ y ∈ literaturePiece39 W i j (n+1), actualCOSDocumentedOmegaQuot39 W i j y = 0 →
      ∃ (x : (zeroCode k (labels H g i j)).X (n+1)), ∃ z, z ∈ literaturePiece39 W i j n ∧
        originalCOSFirstFiltration39 W i j (n+1) x + actualCOSDocumentedOmegaQuot39 W i j z = y) ∧
    (∀ (x : (zeroCode k (labels H g i j)).X (n+1)),
      (∃ z ∈ literaturePiece39 W i j n, actualCOSDocumentedOmegaQuot39 W i j z =
        originalCOSFirstFiltration39 W i j (n+1) x) → x=0)

/-- The original UnitData constructor consumes only the above literature
input, not a chosen grid, Rows axiom, homotopy equivalence or change of
source. All calculations except the named external theorem are internal. -/
def originalCobarUnitDataFromDocumentedCOS35 (W : Objectwise H g u m)
    (cos35 : DocumentedSingletonCohomologyIso39 W) : UnitData (originalCobarChosenGrid21 W) W := by
  let D := originalCobarChosenGrid21 W
  let f := originalCobarHomRows21 W
  let row := originalCobarUniversal_Rows39 W
  refine ⟨f,originalCobarHomRows_strictUnit21 W,originalCobarHomRows_higher21 W,row,?_⟩
  intro i j
  let E := actualCOSIndependentUQuotientEquiv39 W i j
  let d := actualCOSDocumentedOmegaQuot39 W i j
  let q := originalCobarQuotD21 W i j
  let inc := originalCOSFirstFiltration39 W i j
  have first (n : ℤ) (x : (zeroCode k (labels H g i j)).X n) :
      E (inc n x) = (firstMap D f i j n x).val :=
    LinearMap.congr_fun (originalCOSFirstFiltration_agrees_native39 W i j n) x
  have transport (z) : E (d z) = q (E z) := actualCOSDocumentedOmegaQuot_sameQ39 W i j z
  have liftPiece (n : ℤ) (y : originalCobarSlice21 W i j n) :
      ∃ z ∈ literaturePiece39 W i j n, E z = y.val := by
    exact (SetLike.ext_iff.mp (actualCOSOuterQuotInteger_read39 W i j n) y.val).mpr y.property
  have nativePiece (n : ℤ) (z) (hz : z ∈ literaturePiece39 W i j n) :
      E z ∈ originalCobarSlice21 W i j n := by
    exact (SetLike.ext_iff.mp (actualCOSOuterQuotInteger_read39 W i j n) (E z)).mp ⟨z,hz,rfl⟩
  constructor
  · intro n y hy
    change (originalCobarCochain21 W i j).d (n+1) y=0 at hy
    obtain ⟨y',hy',ey⟩ := liftPiece (n+1) y
    have cy : d y'=0 := E.injective (by
      rw [transport,ey,map_zero]
      exact congrArg Subtype.val hy)
    obtain ⟨x,z,hz,s⟩ := (cos35 i j n).1 y' hy' cy
    refine ⟨x,rfl,⟨E z,nativePiece n z hz⟩,?_⟩
    apply Subtype.ext
    change (firstMap D f i j (n+1) x).val + q (E z) = y.val
    calc
      _ = E (inc (n+1) x) + E (d z) := congrArg₂ (·+·) (first (n+1) x).symm (transport z).symm
      _ = E (inc (n+1) x + d z) := (map_add E _ _).symm
      _ = y.val := (congrArg E s).trans ey
  · rintro n x _ ⟨w,hw⟩
    obtain ⟨z,hz,ez⟩ := liftPiece n w
    have zw : q w.val = (firstMap D f i j (n+1) x).val := congrArg Subtype.val hw
    have hd : d z = inc (n+1) x := E.injective (by
      rw [transport,ez,zw,first])
    have hx : x=0 := (cos35 i j n).2 x ⟨z,hz,hd⟩
    subst x
    exact ⟨0,rfl⟩

#print axioms originalCobarUnitDataFromDocumentedCOS35
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end