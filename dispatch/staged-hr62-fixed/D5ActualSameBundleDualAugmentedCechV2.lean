import D5ActualSameBundleDualPositiveCech
import D5ActualCechOriginalAugmentationAlg
import D5ActualCechZeroOriginalEntry

/-! The actual dual partner inherits the full augmented exact row:
positive exactness transfers from the same originally chosen bundle,
and the degree-zero argument is the actual sheaf gluing for the dual. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}
  {B : Type u} [CommRing B]

theorem sameActualBundleDualAugmentedCech
    (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces U N)
    (a : B →+* chartRing (⊤ : X.Opens)) (D : NativeActualDualCechFrame U T N)
    (cover : (⨆ j, U j) = ⊤)
    (overlapN : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData N (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t))
    (actualT :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
      let r := (P.nonemptyRestrictions a).asStrict.edges
      Augmented (nativeActualCechOriginalAugmentation T U a).toLinearMap (delta r 0)
        (fun n => delta r (n+1))) :
    letI : Algebra B (End N) := nativeActualGlobalEndBaseAlgebra a N
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U N s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) N
    let r := (Q.nonemptyRestrictions a).asStrict.edges
    Augmented (nativeActualCechOriginalAugmentation N U a).toLinearMap (delta r 0)
      (fun n => delta r (n+1)) := by
  letI : Algebra B (End N) := nativeActualGlobalEndBaseAlgebra a N
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U N s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) N
  let r := (Q.nonemptyRestrictions a).asStrict.edges
  let i := (nativeActualCechOriginalAugmentation N U a).toLinearMap
  have entry (f : End N) : i f = originalEntry (U := U) (T := N) f :=
    funext fun s => nativeActualCechOriginalAugmentation_reads N U a f s
  have asFunction : (⇑i : End N → Slots (NativeActualCechEndSlot U N) 0) =
      originalEntry (U := U) (T := N) := funext entry
  have inj : Function.Injective i := asFunction.symm ▸ Q.originalEntry_injective a cover overlapN
  have hz : Function.Exact i (delta r 0) := by
    rw [asFunction]
    exact Q.originalEntry_exact a cover overlapN
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  exact ⟨inj, hz, P.sameActualBundleDualPositive_exact Q a D 0 actualT.one,
    fun n => P.sameActualBundleDualPositive_exact Q a D (n+1) (actualT.higher n)⟩

#print axioms sameActualBundleDualAugmentedCech
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
