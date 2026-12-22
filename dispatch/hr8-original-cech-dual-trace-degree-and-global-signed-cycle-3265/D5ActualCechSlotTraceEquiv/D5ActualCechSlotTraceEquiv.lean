import D5ActualCechDualFaceRead

/-! Assemble the genuine chart-ring trace duals of the actual End
slots, ordered by the original intersection degree. The base
module action on both sides is the same composition of Γ(O_X)
with the true open restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]

def nativeActualCechCovectorBaseModule (a : B →+* chartRing (⊤ : X.Opens))
    (U : Fin m → X.Opens) (T : X.Modules) (s : Finset (Fin m)) :
    Module B (NativeActualCechCovectorSlot U T s) := by
  let V := nativeAtlasFiniteIntersection U s
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  let b : B →+* A := nativeActualOpenBaseScalar a V
  exact Module.compHom (Module.Dual A (Module.End A (chartSections V T))) b

namespace NativeActualCechLocalizedFaces

def traceSlotEquiv (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Module B (NativeActualCechEndSlot U T s) :=
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : Module B (NativeActualCechCovectorSlot U T s) := nativeActualCechCovectorBaseModule a U T s
    NativeActualCechEndSlot U T s ≃ₗ[B] NativeActualCechCovectorSlot U T s := by
  let V := nativeAtlasFiniteIntersection U s
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  let b : B →+* A := nativeActualOpenBaseScalar a V
  letI : Module B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseModule a V T
  letI : Module B (NativeActualCechCovectorSlot U T s) := nativeActualCechCovectorBaseModule a U T s
  let e : NativeActualCechEndSlot U T s ≃ₗ[A] NativeActualCechCovectorSlot U T s :=
    (P.traceRetract s hs).traceForm
  refine { toFun := e
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv
           map_add' := e.map_add
           map_smul' := ?_ }
  intro x y
  change e (b x • y) = b x • e y
  exact e.map_smul (b x) y

def traceDegreeEquiv (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    Slots (NativeActualCechEndSlot U T) n ≃ₗ[B] Slots (NativeActualCechCovectorSlot U T) n := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact LinearEquiv.piCongrRight fun s : Intersection m n =>
    P.traceSlotEquiv a s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos n))

end NativeActualCechLocalizedFaces

#print axioms nativeActualCechCovectorBaseModule
#print axioms NativeActualCechLocalizedFaces.traceSlotEquiv
#print axioms NativeActualCechLocalizedFaces.traceDegreeEquiv
end HigherReconstruction.D5ActualAffine
end
