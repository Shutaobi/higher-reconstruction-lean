import D5ActualCechSameCoverGlobalHZero

/-! On the same actual atlas and sheaf, changing which global structure
ring acts does not change the underlying augmentation or any signed
face sum. Hence the actual augmented row proved after the first arc
can be read over the genuine affine arc contraction target before
the second (completion) base change. It is not a flatness claim over
either ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B D : Type u} [CommRing B] [CommRing D]
variable {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}

theorem nativeActualOriginalAugmentedRow_same_atlas_rebase
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (b : D →+* chartRing (⊤ : X.Opens))
    (exactRow : nativeActualOriginalAugmentedRow P a) :
    nativeActualOriginalAugmentedRow P b := by
  letI : Algebra D (End T) := nativeActualGlobalEndBaseAlgebra b T
  letI : ∀ s, Algebra D (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra b (nativeAtlasFiniteIntersection U s) T
  let ρ := (P.nonemptyRestrictions b).asStrict.edges
  change Augmented (nativeActualCechOriginalAugmentation T U b).toLinearMap (delta ρ 0)
    (fun n => delta ρ (n+1))
  exact ⟨exactRow.inject, exactRow.zero, exactRow.one, exactRow.higher⟩

#print axioms nativeActualOriginalAugmentedRow_same_atlas_rebase
end HigherReconstruction.D5ActualAffine
end
