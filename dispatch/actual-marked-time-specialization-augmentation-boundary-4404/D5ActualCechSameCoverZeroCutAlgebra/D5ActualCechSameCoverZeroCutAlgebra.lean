import D5ActualCechSameCoverAugmentComparison

/-! The multiplicative degree-zero reduction is the actual pullback
End comparison applied to 1⊗x. Its B-algebra action is the exact one
from the same two chart scalar maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
local notation "E" => NativeActualCechEndSlot U T
local notation "F" => NativeActualCechEndSlot (nativeActualInverseAtlas g U) T'

def actualTimeCutZeroAlgHom
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T) :
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Algebra B (F s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A))
        (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    Slots E 0 →ₐ[B] Slots F 0 := by
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Algebra A (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, IsScalarTower B A (F s) := fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact ((C.compareZeroAlgebra P).toAlgHom.restrictScalars B).comp
    (Algebra.TensorProduct.includeRight : Slots E 0 →ₐ[B] A ⊗[B] Slots E 0)

theorem actualTimeCutZeroAlgHom_read
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T) :
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    ∀ x : Slots E 0, C.actualTimeCutZeroAlgHom P x = C.compareZeroAlgebra P ((1 : A) ⊗ₜ[B] x) :=
  fun _ => rfl

#print axioms actualTimeCutZeroAlgHom
#print axioms actualTimeCutZeroAlgHom_read
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
