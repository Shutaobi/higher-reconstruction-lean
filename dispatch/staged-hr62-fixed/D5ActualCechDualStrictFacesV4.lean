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

private def transportActualNonemptyRestrictions
    {E D : Finset (Fin m) → Type u}
    [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]
    [∀ s, AddCommGroup (D s)] [∀ s, Module B (D s)]
    (R : NonemptyStrictRestrictions (B := B) (E := E))
    (q : ∀ s, s.Nonempty → E s ≃ₗ[B] D s) :
    NonemptyStrictRestrictions (B := B) (E := D) where
  restrict {s t} hs h := transport (q s hs) (q t (hs.mono h)) (R.restrict hs h)
  trans := by
    intro s t v hs ht h k x
    exact traceFaceTransport_trans (q s hs) (q t ht) (q v (ht.mono k))
      (R.restrict hs h) (R.restrict ht k) (R.restrict hs (h.trans k))
      (R.trans hs ht h k) x

namespace NativeActualCechLocalizedFaces

def traceDualRestrictions (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) :
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    NonemptyStrictRestrictions (B := B) (E := NativeActualCechCovectorSlot U T) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact transportActualNonemptyRestrictions
    (E := NativeActualCechEndSlot U T) (D := NativeActualCechCovectorSlot U T)
    (P.nonemptyRestrictions a) (fun s hs => P.traceSlotEquiv a s hs)

variable (P : NativeActualCechLocalizedFaces U T)
  (a : B →+* chartRing (⊤ : X.Opens))

theorem traceDualRestrictions_reads {s t : Finset (Fin m)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (d : NativeActualCechCovectorSlot U T s) :
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    (traceDualRestrictions P a).restrict hs h d = P.traceDualFace hs ht h d :=
  rfl

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions
#print axioms NativeActualCechLocalizedFaces.traceDualRestrictions_reads
end HigherReconstruction.D5ActualAffine
end
