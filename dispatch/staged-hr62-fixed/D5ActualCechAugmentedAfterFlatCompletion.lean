import D5ActualCechSameCoverAugmentedAfterTensor

/-! A flat second contraction base change preserves the actual
augmented row, not only its global degree-zero End algebra.
Only the signed pullback comparisons and the genuine target
atlas are used to identify the target positive cochain maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] [Module.Flat B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem actualInverseAugmented_after_flat_completion
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (augmented : nativeActualOriginalAugmentedRow P aX)
    (cover : (⨆ j, U j) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t)) :
    nativeActualOriginalAugmentedRow Q aY := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  have flatRow := complete A augmented
  have positive : nativeActualPositiveExactnessAfterTensor A P aX := by
    intro n
    cases n with
    | zero => exact flatRow.one
    | succ n => exact flatRow.higher n
  exact C.actualInverseAugmented_of_signed_tensor_exact P Q positive cover overlap

#print axioms actualInverseAugmented_after_flat_completion
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
