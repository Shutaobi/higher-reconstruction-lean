import D5ActualCechSameCoverGlobalHZero
import D5ActualCechNonemptySignedBase

/-! On the very same sheaf and ordered affine opens, choosing
different localization/frame proofs does not change the actual End
restriction or any signed differential. The generator read of the
geometric face characterizes it independently of the denominators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → X.Opens} {T : X.Modules}

theorem NativeActualCechLocalizedFaces.face_same_value
    (P Q : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t) (f : NativeActualCechEndSlot U T s) :
    (P.face hs h).map f = (Q.face hs h).map f := by
  let V := nativeAtlasFiniteIntersection U s
  let W := nativeAtlasFiniteIntersection U t
  let k : W ≤ V := nativeAtlasFiniteIntersection_subset U h
  obtain ⟨j, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen V W k T
    (P.denominators hs h) (P.ringLoc hs h) (P.modLoc hs h) f
  exact (unique _ ((P.face hs h).reads f)).trans (unique _ ((Q.face hs h).reads f)).symm

theorem NativeActualCechLocalizedFaces.delta_same_face_value
    (P Q : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens))
    (n : ℕ) (x : Slots (NativeActualCechEndSlot U T) n) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    delta (P.nonemptyRestrictions a).asStrict.edges n x =
      delta (Q.nonemptyRestrictions a).asStrict.edges n x := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  let P' := P.nonemptyRestrictions a
  let Q' := Q.nonemptyRestrictions a
  change delta P'.asStrict.edges n x = delta Q'.asStrict.edges n x
  funext s
  rw [delta_apply, delta_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [P'.original_delta_only_nonempty n x s i, Q'.original_delta_only_nonempty n x s i]
  let h := Finset.erase_subset i.val s.val
  let hs := orderedCechIntersection_nonempty (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i)
  exact congrArg (fun f : NativeActualCechEndSlot U T s.val => sign s.val i.val • f)
    (P.face_same_value Q hs h (x (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i)))

theorem nativeActualOriginalAugmentedRow_of_face_certificates
    (P Q : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens))
    (old : nativeActualOriginalAugmentedRow P a) :
    nativeActualOriginalAugmentedRow Q a := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let i := (nativeActualCechOriginalAugmentation T U a).toLinearMap
  let d (n : ℕ) := delta (P.nonemptyRestrictions a).asStrict.edges n
  let e (n : ℕ) := delta (Q.nonemptyRestrictions a).asStrict.edges n
  have same (n : ℕ) : (⇑(d n) : Slots (NativeActualCechEndSlot U T) n →
      Slots (NativeActualCechEndSlot U T) (n+1)) = ⇑(e n) :=
    funext (P.delta_same_face_value Q a n)
  have h : Augmented i (d 0) (fun n => d (n+1)) := old
  change Augmented i (e 0) (fun n => e (n+1))
  refine ⟨h.inject, ?_, ?_, ?_⟩
  · change Function.Exact (⇑i) (⇑(e 0))
    rw [← same 0]
    exact h.zero
  · change Function.Exact (⇑(e 0)) (⇑(e 1))
    rw [← same 0, ← same 1]
    exact h.one
  · intro n
    change Function.Exact (⇑(e (n+1))) (⇑(e (n+1+1)))
    rw [← same (n+1), ← same (n+1+1)]
    exact h.higher n

#print axioms NativeActualCechLocalizedFaces.face_same_value
#print axioms NativeActualCechLocalizedFaces.delta_same_face_value
#print axioms nativeActualOriginalAugmentedRow_of_face_certificates
end HigherReconstruction.D5ActualAffine
end
