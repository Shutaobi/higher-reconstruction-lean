import D5ActualCechSameCoverGlobalHZero
import D5ActualCechSameAtlasDeltaRebase

/-! Exactness of the same actual augmented row can be read over the
affine arc contraction's genuine scalar map after having been proved
over the disk. All underlying maps are preserved; no new flatness
assumption and no comparison with a different sheaf enters. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B D : Type u} [CommRing B] [CommRing D]
variable {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}

theorem nativeActualOriginalAugmentedRow_same_atlas_rebase
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (b : D →+* chartRing (⊤ : X.Opens))
    (exactRow : nativeActualOriginalAugmentedRow P a) :
    nativeActualOriginalAugmentedRow P b := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  letI : Algebra D (End T) := nativeActualGlobalEndBaseAlgebra b T
  letI : ∀ s, Algebra D (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra b (nativeAtlasFiniteIntersection U s) T
  let iₐ := (nativeActualCechOriginalAugmentation T U a).toLinearMap
  let iᵦ := (nativeActualCechOriginalAugmentation T U b).toLinearMap
  let dₐ (n : ℕ) := delta (P.nonemptyRestrictions a).asStrict.edges n
  let dᵦ (n : ℕ) := delta (P.nonemptyRestrictions b).asStrict.edges n
  have hi : (⇑iₐ : End T → Slots (NativeActualCechEndSlot U T) 0) = ⇑iᵦ := rfl
  have hd (n : ℕ) : (⇑(dₐ n) : Slots (NativeActualCechEndSlot U T) n →
      Slots (NativeActualCechEndSlot U T) (n+1)) = ⇑(dᵦ n) :=
    funext (nativeActualAtlasDelta_same_underlying P a b n)
  have src : Augmented iₐ (dₐ 0) (fun n => dₐ (n+1)) := exactRow
  change Augmented iᵦ (dᵦ 0) (fun n => dᵦ (n+1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Function.Injective (⇑iᵦ)
    rw [← hi]
    exact src.inject
  · change Function.Exact (⇑iᵦ) (⇑(dᵦ 0))
    rw [← hi, ← hd 0]
    exact src.zero
  · change Function.Exact (⇑(dᵦ 0)) (⇑(dᵦ 1))
    rw [← hd 0, ← hd 1]
    exact src.one
  · intro n
    change Function.Exact (⇑(dᵦ (n+1))) (⇑(dᵦ (n+1+1)))
    rw [← hd (n+1), ← hd (n+1+1)]
    exact src.higher n

#print axioms nativeActualOriginalAugmentedRow_same_atlas_rebase
end HigherReconstruction.D5ActualAffine
end
