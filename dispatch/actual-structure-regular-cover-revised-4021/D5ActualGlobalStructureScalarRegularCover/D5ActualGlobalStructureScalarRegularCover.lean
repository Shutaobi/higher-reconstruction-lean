import D5ActualOpenSpecSectionIsoOverOpen
import D5ActualStructureModuleFiniteProjective
import D5ActualAtlasSectionsGluing

/-! An actual structure scalar regular on each chart is regular on
the global ring: the true restriction maps are read through the same
affine inclusions, and sheaf separation concludes the equality. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {R : CommRingCat.{u}} {I : Type v}

theorem nativeActualGlobalStructure_mul_injective_on_chartCover
    (π : X ⟶ Spec R) (A : I → CommRingCat.{u})
    (j : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (cover : (⨆ i, (j i).opensRange) = ⊤)
    (b : ∀ i, R ⟶ A i) (reads : ∀ i, j i ≫ π = Spec.map (b i)) (a : R)
    (regular : ∀ i, Function.Injective (fun x : A i => (b i).hom a * x)) :
    Function.Injective (fun x : X.presheaf.obj (op (⊤ : X.Opens)) => nativeActualContractionGammaHom π a * x) := by
  intro x y h
  let U := fun i => (j i).opensRange
  let O := nativeStructureModule X
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨O.val.presheaf, O.isSheaf⟩
  apply F.eq_of_locally_eq' U ⊤ (fun i => homOfLE (le_top : U i ≤ ⊤)) cover.ge x y
  intro i
  let q : (X.presheaf.obj (op (⊤ : X.Opens))) →+* (X.presheaf.obj (op (U i))) :=
    nativeActualOpenRingRestriction ⊤ (U i) le_top
  let E := nativeActualOpenSpecSectionIso_overOpen (j i) (U i) rfl
  let f : (X.presheaf.obj (op (⊤ : X.Opens))) →+* A i := E.hom.hom.comp q
  have read : f (nativeActualContractionGammaHom π a) = (b i).hom a :=
    nativeActualOpenSpecSectionIso_overOpen_reads_scalar (j i) (U i) rfl π (b i) (reads i) a
  have hf := congrArg f h
  change f (nativeActualContractionGammaHom π a * x) = f (nativeActualContractionGammaHom π a * y) at hf
  rw [map_mul, map_mul, read] at hf
  change q x = q y
  exact E.commRingCatIsoToRingEquiv.injective (regular i hf)

#print axioms nativeActualGlobalStructure_mul_injective_on_chartCover
end HigherReconstruction.D5ActualAffine
end
