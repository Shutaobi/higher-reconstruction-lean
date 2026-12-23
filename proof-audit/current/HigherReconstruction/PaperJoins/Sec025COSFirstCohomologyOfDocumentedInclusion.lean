import HigherReconstruction.PaperJoins.Sec025COSDocumentedProposition35ToNativeUnit
import HigherReconstruction.PaperJoins.Sec025COSIndependentDegreewiseChainIso

/-! Exact literature interface: quasi-full-faithfulness of the explicit
F¹ inclusion into the independent U quotient means ordinary bijectivity
of a specified map on H. No representative-selection, kernel, or image
hypothesis is asked of the citation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched DiagonalClasses
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def documentedSingletonCycles39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n →ₗ[k] cycles (actualCOSDocumentedCochain39 W i j) n := by
  let η := actualCOSNativeToDocumentedUSlice39 W i j
  let D := originalCobarChosenGrid21 W
  let f := originalCobarHomRows21 W
  let E := actualCOSDocumentedCochain39 W i j
  let F : (zeroCode k (labels H g i j)).X n →ₗ[k] E.X n := (η n).toLinearMap.comp (firstMap D f i j n)
  refine F.codRestrict (cycles E n) ?_
  intro x
  change E.d n ((η n) (firstMap D f i j n x))=0
  apply (η (n+1)).symm.injective
  rw [map_zero]
  change (η (n+1)).symm (actualCOSDocumentedOmegaDegree39 W i j n ((η n) (firstMap D f i j n x)))=0
  rw [actualCOSDocumentedOmegaDegree_sameNative39,LinearEquiv.symm_apply_apply]
  exact first_closed D f W (originalCobarUniversal_Rows39 W) i j n x

/-- Its true underlying vector is the documented one-block inclusion
into the independently generated two-relation ideal quotient. -/
theorem documentedSingletonCycles_underlying39 (W : Objectwise H g u m) (i j : O) (n : ℤ)
    (x : (zeroCode k (labels H g i j)).X n) :
    ((documentedSingletonCycles39 W i j n x).val).val=originalCOSFirstFiltration39 W i j n x := by
  let η := actualCOSNativeToDocumentedUSlice39 W i j
  let T := actualCOSIndependentUQuotientEquiv39 W i j
  let f := firstMap (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) i j n
  apply T.injective
  have s : T (originalCOSFirstFiltration39 W i j n x)=(f x).val :=
    LinearMap.congr_fun (originalCOSFirstFiltration_agrees_native39 W i j n) x
  calc
    _ = (f x).val :=
      congrArg Subtype.val ((η n).symm_apply_apply (f x))
    _ = _ := s.symm

/-- Consume exactly the citation as bijectivity on cohomology of its
own literal first-filtration inclusion. -/
theorem documentedSingletonRepresentativeCriterion39 (W : Objectwise H g u m)
    (literature : ∀ (i j : O) (n : ℤ), Function.Bijective
      ((DiagonalClasses.cls (actualCOSDocumentedCochain39 W i j) n).comp
        (documentedSingletonCycles39 W i j n))) : DocumentedSingletonCohomologyIso39 W := by
  intro i j n
  let E := actualCOSDocumentedCochain39 W i j
  let r := documentedSingletonCycles39 W i j
  have good := fromCycles_quasi r (literature i j)
  constructor
  · intro y hy hcy
    let a : E.X (n+1) := ⟨y,hy⟩
    have closed : E.d (n+1) a=0 := Subtype.ext hcy
    obtain ⟨x,_,z,h⟩ := good.lift n a closed
    refine ⟨x,z.val,z.property,?_⟩
    have eq : (r (n+1) x).val.val + actualCOSDocumentedOmegaQuot39 W i j z.val = y :=
      congrArg Subtype.val h
    exact (congrArg (fun t => t + actualCOSDocumentedOmegaQuot39 W i j z.val)
      (documentedSingletonCycles_underlying39 W i j (n+1) x).symm).trans eq
  · rintro x ⟨z,hz,e⟩
    let a : E.X n := ⟨z,hz⟩
    have b : E.d n a=(fromCycles r).app (n+1) x := Subtype.ext
      (e.trans (documentedSingletonCycles_underlying39 W i j (n+1) x).symm)
    obtain ⟨v,h⟩ := good.detect n x rfl ⟨a,b⟩
    exact h.symm

def originalCobarUnitDataFromCitedCohomology39 (W : Objectwise H g u m)
    (literature : ∀ (i j : O) (n : ℤ), Function.Bijective
      ((DiagonalClasses.cls (actualCOSDocumentedCochain39 W i j) n).comp
        (documentedSingletonCycles39 W i j n))) : UnitData (originalCobarChosenGrid21 W) W :=
  originalCobarUnitDataFromDocumentedCOS35 W (documentedSingletonRepresentativeCriterion39 W literature)

#print axioms documentedSingletonCycles_underlying39
#print axioms documentedSingletonRepresentativeCriterion39
#print axioms originalCobarUnitDataFromCitedCohomology39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end