import D5ActualCechDualStrictFaces

/-! A signed Čech term will use this exact naturality read on
one actual face. Expand neither the signed sums nor the
original localization objects here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))

theorem traceSlotEquiv_apply {s : Finset (Fin m)} (hs : s.Nonempty)
    (x : NativeActualCechEndSlot U T s) :
    P.traceSlotEquiv a s hs x = (P.traceRetract s hs).traceForm x :=
  rfl

theorem traceDegreeEquiv_apply (n : ℕ) (x : Slots (NativeActualCechEndSlot U T) n)
    (s : Intersection m n) (hs : s.val.Nonempty) :
    P.traceDegreeEquiv a n x s = P.traceSlotEquiv a s.val hs (x s) :=
  rfl

theorem traceDualRestrictions_on_original_end {s t : Finset (Fin m)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (x : NativeActualCechEndSlot U T s) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    (P.traceDualRestrictions a).restrict hs h (P.traceSlotEquiv a s hs x) =
      P.traceSlotEquiv a t ht ((P.nonemptyRestrictions a).restrict hs h x) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  let f := (P.traceRetract s hs).traceForm
  let g := (P.traceRetract t ht).traceForm
  let r := P.face hs h
  rw [P.traceDualRestrictions_reads a hs ht h, P.traceSlotEquiv_apply a hs, P.traceSlotEquiv_apply a ht]
  have conj : P.traceDualFace hs ht h (f x) = g (r.map (f.symm (f x))) := rfl
  refine conj.trans ?_
  exact congrArg (fun y : NativeActualCechEndSlot U T s => g (r.map y)) (f.symm_apply_apply x)

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.traceSlotEquiv_apply
#print axioms NativeActualCechLocalizedFaces.traceDegreeEquiv_apply
#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions_on_original_end
end HigherReconstruction.D5ActualAffine
end
