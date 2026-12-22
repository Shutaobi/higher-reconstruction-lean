import D5ActualCechAugmentedAfterFlatCompletion
import D5ActualCechAugmentedSameAtlasRebase

/-! Positive exactness on the actual completed same-bundle atlas is
transported from the original tilting row, through the non-flat disk
step with flat positive slots, a rebase of the same middle maps, and
flat completion along the true affine arc target. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y Z : Scheme.{u}} {B A S D : Type u} [CommRing B] [CommRing A] [CommRing S] [CommRing D]
variable [Algebra B A] [Algebra S D] [Module.Flat S D]
variable {m : ℕ} {g : Y ⟶ X} {k : Z ⟶ Y} {U : Fin m → X.Opens} {V : Fin m → Y.Opens}
variable {W : Fin m → Z.Opens} {T : X.Modules} {T' : Y.Modules} {T'' : Z.Modules}
variable {a₀ : B →+* chartRing (⊤ : X.Opens)} {a₁ : A →+* chartRing (⊤ : Y.Opens)}
variable {b₁ : S →+* chartRing (⊤ : Y.Opens)} {b₂ : D →+* chartRing (⊤ : Z.Opens)}

theorem nativeActualTwoStageAugmentedCompleted_rebase_middle
    (C₁ : NativeActualCechPullbackData g U T T' a₀ a₁)
    (C₂ : NativeActualCechPullbackData k V T' T'' b₁ b₂)
    (sameV : V = nativeActualInverseAtlas g U) (sameW : W = nativeActualInverseAtlas k V)
    (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces V T')
    (R : NativeActualCechLocalizedFaces W T'')
    (augmented : nativeActualOriginalAugmentedRow P a₀)
    (terms :
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a₀ (nativeAtlasFiniteIntersection U s) T
      ∀ n, Module.Flat B (Positive m (NativeActualCechEndSlot U T) n))
    (cover : (⨆ j, U j) = ⊤)
    (overlap₁ : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t))
    (overlap₂ : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T''
      (nativeActualCechZeroOpen W s) (nativeActualCechZeroOpen W t)) :
    nativeActualOriginalAugmentedRow R b₂ := by
  subst V
  subst W
  have first := C₁.actualInverseAugmented_after_first_tensor P Q augmented terms cover overlap₁
  have middle := nativeActualOriginalAugmentedRow_same_atlas_rebase Q a₁ b₁ first
  exact C₂.actualInverseAugmented_after_flat_completion Q R middle
    (nativeActualInverseAtlas_cover g U cover) overlap₂

#print axioms nativeActualTwoStageAugmentedCompleted_rebase_middle
end HigherReconstruction.D5ActualAffine
end
