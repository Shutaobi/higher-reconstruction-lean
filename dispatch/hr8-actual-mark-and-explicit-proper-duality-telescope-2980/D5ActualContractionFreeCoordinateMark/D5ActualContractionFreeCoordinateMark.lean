import D5ActualContractionFreeCoordinatePush

/-! The actual original O-idempotent becomes the literal
(1,0)-free projection in the coordinates coming from its own
global j/p splitting, not an arbitrary marked End isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeActualContractionFreeCoordinatePush_reads_original_mark
    (π : X ⟶ Spec R) (topIso : IsIso π.appTop) {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) (e₀ : End T) (mark : p ≫ j = e₀) :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    ∀ x : R × LinearMap.ker F.proj,
      nativeActualContractionFreeCoordinatePush π topIso j p split e₀ x = (x.1,0) := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
    nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  let L := nativeActualContractionGlobalStructureLinearEquiv π topIso
  have placed (y : NativeActualGlobalSections T) : nativeActualGlobalEndPush a T e₀ y =
      F.inc (F.proj y) := by
    change nativeActualGlobalEndPush a T e₀ y =
      nativeActualGlobalSectionBaseMap a j (L (L.symm (nativeActualGlobalSectionBaseMap a p y)))
    rw [L.apply_symm_apply, nativeActualGlobalEndPush_reads_original_mark a j p e₀ mark y]
  change ∀ x : R × LinearMap.ker F.proj,
    F.endCoordinates (nativeActualGlobalEndPush a T e₀) x = (x.1,0)
  intro x
  change F.endCoordinates (nativeActualGlobalEndPush a T e₀) x = (x.1,0)
  rw [F.endCoordinates_reads, placed, F.coordinates_original_free]
  have exactFirst : F.proj (F.coordinates.symm x) = x.1 :=
    congrArg Prod.fst (F.coordinates.apply_symm_apply x)
  rw [exactFirst]

#print axioms nativeActualContractionFreeCoordinatePush_reads_original_mark
end HigherReconstruction.D5ActualAffine
end
