import D5ActualCechAugmentedAfterFlatCompletion
import D5ActualCechAugmentedSameAtlasRebase

/-! The positive part of the two-stage actual Čech tensor proof.
The original nonflat pullback is handled by the existing bounded-flat
augmented-row theorem. The second map is the genuine flat completion;
its full augmented row, rather than only its zero cycles, is retained. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

section TwoStages
variable {X Y Z : Scheme.{u}} {B A S D : Type u} [CommRing B] [CommRing A] [CommRing S] [CommRing D]
variable [Algebra B A] [Algebra S D] [Module.Flat S D]
variable {m : ℕ} {g : Y ⟶ X} {k : Z ⟶ Y} {U : Fin m → X.Opens} {V : Fin m → Y.Opens}
variable {W : Fin m → Z.Opens} {T : X.Modules} {T' : Y.Modules} {T'' : Z.Modules}
variable {a₀ : B →+* chartRing (⊤ : X.Opens)} {a₁ : A →+* chartRing (⊤ : Y.Opens)}
variable {b₁ : S →+* chartRing (⊤ : Y.Opens)} {b₂ : D →+* chartRing (⊤ : Z.Opens)}

theorem nativeActualTwoStageOriginalAugmented_rebase_middle81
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
    (cover : (⨆ i, U i) = ⊤)
    (overlap₁ : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t))
    (overlap₂ : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T''
      (nativeActualCechZeroOpen W s) (nativeActualCechZeroOpen W t)) :
    nativeActualOriginalAugmentedRow R b₂ := by
  subst V
  subst W
  have midA := C₁.actualInverseAugmented_after_first_tensor P Q augmented terms cover overlap₁
  have midS := nativeActualOriginalAugmentedRow_same_atlas_rebase Q a₁ b₁ midA
  exact C₂.actualInverseAugmented_after_flat_completion Q R midS
    (nativeActualInverseAtlas_cover g U cover) overlap₂
end TwoStages

#print axioms nativeActualTwoStageOriginalAugmented_rebase_middle81
end HigherReconstruction.D5ActualAffine
end
