import D5ActualCechOriginalAugmentationAlg
import D5ActualCechZeroOriginalEntry

/-! The actual target global augmentation is injective and has the
true signed zero kernel as its image. Its algebra is over the target
base A, while the differential may be read over the original base B
through the same actual A scalars. This does not assert exactness in
positive degrees or assume that the global section tensor is correct. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {U : Fin m → Y.Opens} {T : Y.Modules}

theorem actualTargetAugmentation_exact_zero
    (P : NativeActualCechLocalizedFaces U T) (a : A →+* chartRing (⊤ : Y.Opens))
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    letI : Algebra A (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Algebra A (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule (a.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U s) T
    let r := (P.nonemptyRestrictions (a.comp (algebraMap B A))).asStrict.edges
    let i := nativeActualCechOriginalAugmentation T U a
    Function.Injective i ∧ Function.Exact i (delta r 0) := by
  letI : Algebra A (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra A (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule (a.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U s) T
  let i := nativeActualCechOriginalAugmentation T U a
  let r := (P.nonemptyRestrictions (a.comp (algebraMap B A))).asStrict.edges
  have read : (⇑i : End T → Slots (NativeActualCechEndSlot U T) 0) = originalEntry (U:=U) (T:=T) :=
    funext fun f => funext fun s => nativeActualCechOriginalAugmentation_reads T U a f s
  change Function.Injective (⇑i) ∧ Function.Exact (⇑i) (delta r 0)
  rw [read]
  exact ⟨P.originalEntry_injective (a.comp (algebraMap B A)) cover overlap,
    P.originalEntry_exact (a.comp (algebraMap B A)) cover overlap⟩

#print axioms actualTargetAugmentation_exact_zero
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
