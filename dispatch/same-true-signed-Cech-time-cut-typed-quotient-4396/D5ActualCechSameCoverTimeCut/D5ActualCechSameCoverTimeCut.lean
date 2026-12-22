import D5ActualCentralCutTensorNaturality
import D5ActualCechSameCoverAugmentComparison

/-! The same completed bundle and its actual pullback, with its signed
section End rows on one ordered cover, commute with literal reduction
by time. This consumes the actual pullback unit/section comparison;
no extra flatness or unmarked central frame is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

local notation "E" => NativeActualCechEndSlot U T
local notation "F" => NativeActualCechEndSlot (nativeActualInverseAtlas g U) T'

def actualTimeCutCechEquiv
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
    (p : Time.FibreMap B A) (hp : algebraMap B A = p.q) (n : ℕ) :
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (E s) := fun s =>
      (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
    letI : ∀ s, Module B (F s) := fun s =>
      nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
        (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    Time.Mod p.t (Slots E n) ≃ₗ[B] Slots F n := by
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (E s) := fun s =>
    (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
  letI : ∀ s, Module B (F s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  exact Time.actualCentralCutTermEquiv p hp (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) n)

theorem actualTimeCutCechEquiv_signed
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (p : Time.FibreMap B A) (hp : algebraMap B A = p.q) (n : ℕ) :
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (E s) := fun s =>
      (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
    letI : ∀ s, Module B (F s) := fun s =>
      nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
        (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    let d := delta (P.nonemptyRestrictions aX).asStrict.edges n
    let d' := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges n
    ∀ x : Time.Mod p.t (Slots E n),
      C.actualTimeCutCechEquiv P p hp (n+1) (Time.cut p.t d x) =
        d' (C.actualTimeCutCechEquiv P p hp n x) := by
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (E s) := fun s =>
    (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
  letI : ∀ s, Module B (F s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  exact fun (x : Time.Mod p.t (Slots E n)) =>
    Time.actualCentralCutTermEquiv_comp p hp
      (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) n)
      (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) (n+1))
      (delta (P.nonemptyRestrictions aX).asStrict.edges n)
      (delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges n)
      (C.betaBaseLinear_actual_delta P Q n) x

theorem actualTimeCutCechEquiv_reads_zero_ring
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
    (p : Time.FibreMap B A) (hp : algebraMap B A = p.q) :
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (E s) := fun s =>
      (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
    ∀ x : Slots E 0,
      C.actualTimeCutCechEquiv P p hp 0 (Time.reduce p.t (Slots E 0) x) =
        C.compareZeroAlgebra P ((1 : A) ⊗ₜ[B] x) := by
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (E s) := fun s =>
    (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
  letI : ∀ s, Algebra A (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  letI : ∀ s, IsScalarTower B A (F s) := fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  intro x
  have hr : actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 0 ((1 : A) ⊗ₜ[B] x) =
      C.compareZeroAlgebra P ((1 : A) ⊗ₜ[B] x) := by
    funext s
    exact (actualNonemptyBaseSlotsEquiv_tmul A (C.betaBaseLinear P) 0 1 x s).trans
      (C.compareZeroAlgebra_tmul P 1 x s).symm
  exact (Time.actualCentralCutTermEquiv_reads p hp (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 0) x).trans hr

#print axioms actualTimeCutCechEquiv_signed
#print axioms actualTimeCutCechEquiv_reads_zero_ring
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
