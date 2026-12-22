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
    Module B (NativeActualCechCovectorSlot U T s) :=
  Module.compHom (NativeActualCechCovectorSlot U T s)
    (nativeActualOpenBaseScalar a (nativeAtlasFiniteIntersection U s))

namespace NativeActualCechLocalizedFaces

def traceSlotEquiv (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Module B (NativeActualCechEndSlot U T s) :=
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : Module B (NativeActualCechCovectorSlot U T s) := nativeActualCechCovectorBaseModule a U T s
    NativeActualCechEndSlot U T s ≃ₗ[B] NativeActualCechCovectorSlot U T s := by
  let V := nativeAtlasFiniteIntersection U s
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra B A := (nativeActualOpenBaseScalar a V).toAlgebra
  letI : Module B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseModule a V T
  letI : Module B (NativeActualCechCovectorSlot U T s) := nativeActualCechCovectorBaseModule a U T s
  letI : IsScalarTower B A (NativeActualCechEndSlot U T s) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B A (NativeActualCechCovectorSlot U T s) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (P.traceRetract s hs).traceForm.restrictScalars B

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
