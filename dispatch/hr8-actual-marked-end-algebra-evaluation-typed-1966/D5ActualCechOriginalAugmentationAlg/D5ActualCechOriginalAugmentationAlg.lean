import D5ActualGlobalEndAlgebraScalar
import D5ActualCechEndSectionFaces

/-! The multiplication-preserving original augmentation into degree
zero uses evaluation of the same actual sheaf End(T) on the genuine
ordered zero-degree slots. This constructs the map, not acyclicity. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}

def nativeActualCechOriginalAugmentation (T : X.Modules) (U : Fin m → X.Opens)
    (a : B →+* chartRing (⊤ : X.Opens)) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    End T →ₐ[B] Slots (NativeActualCechEndSlot U T) 0 := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  exact augmentationAlg (NativeActualCechEndSlot U T)
    (fun s => nativeActualGlobalEnd_evalAlg a (nativeAtlasFiniteIntersection U s.val) T)

theorem nativeActualCechOriginalAugmentation_reads
    (T : X.Modules) (U : Fin m → X.Opens) (a : B →+* chartRing (⊤ : X.Opens))
    (f : End T) (s : Intersection m 0) :
    nativeActualCechOriginalAugmentation T U a f s =
      evalLinear (nativeAtlasFiniteIntersection U s.val) T f := rfl

#print axioms nativeActualCechOriginalAugmentation
#print axioms nativeActualCechOriginalAugmentation_reads
end HigherReconstruction.D5ActualAffine
end
