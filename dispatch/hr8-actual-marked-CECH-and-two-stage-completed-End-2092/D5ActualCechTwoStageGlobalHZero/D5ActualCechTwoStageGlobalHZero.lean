import D5ActualCechSameCoverAugmentedAfterTensor
import D5ActualCechSameCoverHZeroWithRead

/-! Two successive genuine pullbacks with the same intermediate T.
The second uses the actual intermediate augmented row deduced from
the first signed comparison, not an assumption that completion
commutes with unrelated global sections or termwise adic charts. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y Z : Scheme.{u}} {B A D : Type u} [CommRing B] [CommRing A] [CommRing D]
variable [Algebra B A] [Algebra A D] [Module.Flat A D]
variable {m : ℕ} {g : Y ⟶ X} {k : Z ⟶ Y} {U : Fin m → X.Opens}
variable {T : X.Modules} {T' : Y.Modules} {T'' : Z.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)}
variable {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {aZ : D →+* chartRing (⊤ : Z.Opens)}

def nativeActualTwoStageGlobalHZero
    (C₁ : NativeActualCechPullbackData g U T T' aX aY)
    (C₂ : NativeActualCechPullbackData k (nativeActualInverseAtlas g U) T' T'' aY aZ)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (R : NativeActualCechLocalizedFaces (nativeActualInverseAtlas k (nativeActualInverseAtlas g U)) T'')
    (augmented : nativeActualOriginalAugmentedRow P aX)
    (terms :
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ n, Module.Flat B (Positive m (NativeActualCechEndSlot U T) n))
    (cover : (⨆ i, U i) = ⊤)
    (overlap₁ : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t))
    (overlap₂ : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T''
      (nativeActualCechZeroOpen (nativeActualInverseAtlas k (nativeActualInverseAtlas g U)) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas k (nativeActualInverseAtlas g U)) t)) :
    NativeActualGlobalHZeroWithRead C₁ P × NativeActualGlobalHZeroWithRead C₂ Q := by
  have row₁ := C₁.actualInverseAugmented_after_first_tensor P Q augmented terms cover overlap₁
  exact
    ⟨NativeActualGlobalHZeroWithRead.ofComparison
        (C₁.actualGlobalHZeroComparison_first_tensor P Q augmented terms cover overlap₁),
      NativeActualGlobalHZeroWithRead.ofComparison
        (C₂.actualGlobalHZeroComparison_flat_completion Q R row₁
          (nativeActualInverseAtlas_cover g U cover) overlap₂)⟩

#print axioms nativeActualTwoStageGlobalHZero
end HigherReconstruction.D5ActualAffine
end
