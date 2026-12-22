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

private theorem traceFaceTransport_trans
    {E F G E' F' G' : Type u}
    [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F] [AddCommGroup G] [Module B G]
    [AddCommGroup E'] [Module B E'] [AddCommGroup F'] [Module B F'] [AddCommGroup G'] [Module B G']
    (e : E ≃ₗ[B] E') (f : F ≃ₗ[B] F') (g : G ≃ₗ[B] G')
    (r : E →ₗ[B] F) (s : F →ₗ[B] G) (t : E →ₗ[B] G)
    (comp : ∀ x, s (r x) = t x) (x : E') :
    transport f g s (transport e f r x) = transport e g t x := by
  change g (s (f.symm (f (r (e.symm x))))) = g (t (e.symm x))
  rw [f.symm_apply_apply, comp]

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
  let E : NonemptyStrictRestrictions (B := B) (E := NativeActualCechEndSlot U T) := P.nonemptyRestrictions a
  let q (s : Finset (Fin m)) (hs : s.Nonempty) :
      NativeActualCechEndSlot U T s ≃ₗ[B] NativeActualCechCovectorSlot U T s :=
    P.traceSlotEquiv a s hs
  refine ⟨fun {s t} hs h => transport (q s hs) (q t (hs.mono h)) (E.restrict hs h), ?_⟩
  intro s t v hs ht h k x
  exact traceFaceTransport_trans (q s hs) (q t ht) (q v (ht.mono k))
    (E.restrict hs h) (E.restrict ht k) (E.restrict hs (h.trans k))
    (E.trans hs ht h k) x

theorem traceDualRestrictions_reads {s t : Finset (Fin m)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (d : NativeActualCechCovectorSlot U T s) :
    (traceDualRestrictions P a).restrict hs h d = P.traceDualFace hs ht h d :=
  rfl

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions
#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions_reads
end HigherReconstruction.D5ActualAffine
end
