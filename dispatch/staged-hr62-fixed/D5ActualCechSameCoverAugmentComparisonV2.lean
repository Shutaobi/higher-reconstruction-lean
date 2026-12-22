import D5ActualCechSameCoverSignedPullback
import D5ActualCechNonemptySlotsAlgebra

/-! The degree-zero comparison on the *same* actual inverse cover is
multiplicative. Its first signed face square is exactly the already
constructed B-linear square. The target scalar B is restricted through
its genuine global A action, not a new action on the target chart. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

def compareZeroAlgebra (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T) :
    let E := NativeActualCechEndSlot U T
    let F := NativeActualCechEndSlot (nativeActualInverseAtlas g U) T'
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Algebra A (F s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    (A ⊗[B] Slots E 0) ≃ₐ[A] Slots F 0 := by
  let E := NativeActualCechEndSlot U T
  let F := NativeActualCechEndSlot (nativeActualInverseAtlas g U) T'
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Algebra A (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, IsScalarTower B A (F s) := fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact actualNonemptyTensorSlotsAlgEquiv (C.betaAlg P) 0

theorem compareZeroAlgebra_tmul (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
    (a : A) (x : Slots (NativeActualCechEndSlot U T) 0) (s : Intersection m 0) :
    letI : ∀ t, Algebra B (NativeActualCechEndSlot U T t) := fun t =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U t) T
    C.compareZeroAlgebra P (a ⊗ₜ[B] x) s =
      C.betaAlg P s.val (orderedCechIntersection_nonempty s) (a ⊗ₜ[B] x s) := by
  letI : ∀ t, Algebra B (NativeActualCechEndSlot U T t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U t) T
  letI : ∀ t, Algebra A (NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) t) T'
  exact actualNonemptyTensorSlotsAlg_tmul (C.betaAlg P) 0 a x s

theorem compareZeroAlgebra_signedSquare
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T') :
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s) := fun s =>
      nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
        (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    let d := delta (P.nonemptyRestrictions aX).asStrict.edges 0
    let d' := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges 0
    ∀ z, actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 1 (d.lTensor A z) =
      d' (C.compareZeroAlgebra P z) := by
  let E := NativeActualCechEndSlot U T
  let F := NativeActualCechEndSlot (nativeActualInverseAtlas g U) T'
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Algebra A (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, IsScalarTower B A (F s) := fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let d : Slots E 0 →ₗ[B] Slots E 1 := delta (P.nonemptyRestrictions aX).asStrict.edges 0
  let d' : Slots F 0 →ₗ[B] Slots F 1 := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges 0
  change ∀ z : A ⊗[B] Slots E 0, actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 1 (d.lTensor A z) =
    d' (C.compareZeroAlgebra P z)
  intro z
  have read : C.compareZeroAlgebra P z = actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 0 z :=
    actualNonemptyTensorSlotsAlg_reads_linear (C.betaAlg P) 0 z
  rw [read]
  exact DFunLike.congr_fun (C.betaBaseLinear_actual_delta P Q 0) z

#print axioms compareZeroAlgebra
#print axioms compareZeroAlgebra_tmul
#print axioms compareZeroAlgebra_signedSquare
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
