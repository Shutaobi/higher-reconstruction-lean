import D5ActualCechAugmentedSameAtlasRebase
import D5ActualCechSameCoverHZeroWithRead
import D5ActualCechSameCoverAugmentedAfterTensor

/-! Two actual successive global End comparisons with different
scalars in the middle. The first extension goes to the disk; the
second is flat over the genuine affine surface. We change only
the scalars on the same augmented middle complex, without claiming
that tensoring over the disk is tensoring over the affine surface. -/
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

def nativeActualTwoStageGlobalHZero_rebase_middle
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
    NativeActualGlobalHZeroWithRead C₁ P × NativeActualGlobalHZeroWithRead C₂ Q := by
  subst V
  subst W
  have first := C₁.actualGlobalHZeroComparison_first_tensor P Q augmented terms cover overlap₁
  have midA := C₁.actualInverseAugmented_after_first_tensor P Q augmented terms cover overlap₁
  have midS := nativeActualOriginalAugmentedRow_same_atlas_rebase Q a₁ b₁ midA
  have second := C₂.actualGlobalHZeroComparison_flat_completion Q R midS
    (nativeActualInverseAtlas_cover g U cover) overlap₂
  exact ⟨NativeActualGlobalHZeroWithRead.ofComparison first,
    NativeActualGlobalHZeroWithRead.ofComparison second⟩

#print axioms nativeActualTwoStageGlobalHZero_rebase_middle
end HigherReconstruction.D5ActualAffine
end
