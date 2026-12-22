import D5ActualCechDualStrictFaces

/-! Compare the literal signed Čech differential of the original
End(T) with that of its actual chart-ring dual. Every term is a
genuine original face with the original order sign. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T)
  (a : B →+* chartRing (⊤ : X.Opens))

def signedEndDelta (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    Slots (NativeActualCechEndSlot U T) n →ₗ[B] Slots (NativeActualCechEndSlot U T) (n+1) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  exact delta (P.nonemptyRestrictions a).asStrict.edges n

def signedTraceDualDelta (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    Slots (NativeActualCechCovectorSlot U T) n →ₗ[B] Slots (NativeActualCechCovectorSlot U T) (n+1) := by
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact delta (P.traceDualRestrictions a).asStrict.edges n

theorem traceSignedDelta_commute (n : ℕ) (x : Slots (NativeActualCechEndSlot U T) n) :
    P.signedTraceDualDelta a n (P.traceDegreeEquiv a n x) =
      P.traceDegreeEquiv a (n+1) (P.signedEndDelta a n x) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  funext s
  let E := P.nonemptyRestrictions a
  let D := P.traceDualRestrictions a
  have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos (n+1))
  change delta D.asStrict.edges n (P.traceDegreeEquiv a n x) s =
    P.traceSlotEquiv a s.val hs (delta E.asStrict.edges n x s)
  simp only [delta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (fun z : NativeActualCechCovectorSlot U T s.val => sign s.val i.val • z)
  rw [D.original_delta_only_nonempty, E.original_delta_only_nonempty]
  have hi : (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i).val.Nonempty := Finset.card_pos.mp (by rw [(HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i).property]; exact Nat.succ_pos n)
  let q := P.traceSlotEquiv a (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i).val hi
  let Q := P.traceSlotEquiv a s.val hs
  let h : (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i).val ⊆ s.val := Finset.erase_subset i.val s.val
  change Q (E.restrict hi h (q.symm (q (x (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i))))) = Q (E.restrict hi h (x (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i)))
  rw [q.symm_apply_apply]

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.signedEndDelta
#print axioms NativeActualCechLocalizedFaces.signedTraceDualDelta
#print axioms NativeActualCechLocalizedFaces.traceSignedDelta_commute
end HigherReconstruction.D5ActualAffine
end
