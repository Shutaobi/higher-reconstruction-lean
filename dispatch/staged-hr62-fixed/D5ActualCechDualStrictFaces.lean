import D5ActualCechSlotTraceEquiv
import HigherReconstruction.D5GeoCechPositive

/-! The actual chart-ring covectors form the same ordered diagram
after transport by the perfect local trace. Each new edge reads
the literal dual localization established independently. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T)
  (a : B →+* chartRing (⊤ : X.Opens))

def traceDualRestrictions :
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    NonemptyStrictRestrictions (B := B) (E := NativeActualCechCovectorSlot U T) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  let E := P.nonemptyRestrictions a
  let q (s : Finset (Fin m)) (hs : s.Nonempty) := P.traceSlotEquiv a s hs
  refine ⟨fun {s t} hs h => transport (q s hs) (q t (hs.mono h)) (E.restrict hs h), ?_⟩
  intro s t v hs ht h k x
  change q v (ht.mono k) (E.restrict ht k
      ((q t ht).symm (q t (hs.mono h) (E.restrict hs h ((q s hs).symm x))))) =
    q v (hs.mono (h.trans k)) (E.restrict hs (h.trans k) ((q s hs).symm x))
  rw [(q t ht).symm_apply_apply, E.trans hs ht h k]

theorem traceDualRestrictions_reads {s t : Finset (Fin m)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (d : NativeActualCechCovectorSlot U T s) :
    (P.traceDualRestrictions a).restrict hs h d = P.traceDualFace hs ht h d :=
  rfl

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions
#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions_reads
end HigherReconstruction.D5ActualAffine
end
