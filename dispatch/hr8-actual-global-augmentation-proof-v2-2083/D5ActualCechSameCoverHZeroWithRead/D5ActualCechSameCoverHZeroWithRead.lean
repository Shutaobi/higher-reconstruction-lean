import D5ActualCechSameCoverGlobalHZero

/-! Retain the actual global H⁰ comparison and its defining
augmentation read. A named global endomorphism is recognized
by equality on this real inverse cover, not by its abstract class. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

structure NativeActualGlobalHZeroWithRead
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T) where
  ringIso :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
    (A ⊗[B] End T) ≃ₐ[A] End T'
  reads :
    let U' := nativeActualInverseAtlas g U
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
    letI : ∀ s, Algebra A (NativeActualCechEndSlot U' T' s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' s) T'
    ∀ x, nativeActualCechOriginalAugmentation T' U' aY (ringIso x) =
      C.compareZeroAlgebra P (base A (nativeActualCechOriginalAugmentation T U aX) x)

namespace NativeActualGlobalHZeroWithRead

def ofComparison {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}
    (proved : C.actualGlobalHZeroComparison P) : NativeActualGlobalHZeroWithRead C P := by
  classical
  exact ⟨proved.choose, proved.choose_spec⟩

theorem ringIso_one_tmul_of_actual_slot_read
    {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}
    (global : NativeActualGlobalHZeroWithRead C P)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t))
    (f : End T) (f' : End T')
    (slotRead :
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ s : Intersection m 0, C.betaAlg P s.val (orderedCechIntersection_nonempty s)
        ((1 : A) ⊗ₜ[B] evalLinear (nativeActualCechZeroOpen U s) T f) =
          evalLinear (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s) T' f') :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    global.ringIso ((1 : A) ⊗ₜ[B] f) = f' := by
  let U' := nativeActualInverseAtlas g U
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra A (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' s) T'
  have target := Q.actualTargetAugmentation_exact_zero (B:=B) aY (nativeActualInverseAtlas_cover g U cover) overlap
  apply target.1
  rw [global.reads, base_tmul]
  funext s
  rw [C.compareZeroAlgebra_tmul]
  exact slotRead s

#print axioms ofComparison
#print axioms ringIso_one_tmul_of_actual_slot_read
end NativeActualGlobalHZeroWithRead
end HigherReconstruction.D5ActualAffine
end
