import D5ActualCechTraceFaceOnOriginalEnd
import D5ActualCechSignedFaceNaturality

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
  exact actualTraceDiagramDegreeEquiv_delta
    (P.nonemptyRestrictions a) (P.traceDualRestrictions a) (fun s hs => P.traceSlotEquiv a s hs)
    (fun hs ht h y => P.traceDualRestrictions_on_original_end a hs ht h y) n x

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.signedEndDelta
#print axioms NativeActualCechLocalizedFaces.signedTraceDualDelta
#print axioms NativeActualCechLocalizedFaces.traceSignedDelta_commute
end HigherReconstruction.D5ActualAffine
end
