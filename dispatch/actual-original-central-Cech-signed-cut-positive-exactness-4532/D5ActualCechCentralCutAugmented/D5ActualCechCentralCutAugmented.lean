import D5ActualCechSameCoverTimeCut
import D5ActualCechSameCoverAugmentedAfterTensor
import HigherReconstruction.HAExact

/-! The actual same-bundle t=0 ordered Čech row has no new positive
cohomology. Regularity one step beyond the two original
differentials yields quotient exactness; the actual signed transport
identifies that quotient with the genuine nonflat central-cut face maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y : Scheme.{u}} {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
local notation "V" => nativeActualInverseAtlas g U
local notation "E" => NativeActualCechEndSlot U T
local notation "F" => NativeActualCechEndSlot V T'

theorem actualTimeCutTargetAugmented
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces V T')
    (p : Time.FibreMap B A) (hp : algebraMap B A = p.q)
    (cover : (⨆ j, V j) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T' (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t))
    (old : nativeActualOriginalAugmentedRow P aX)
    (regular :
      letI : ∀ s, Module B (E s) := fun s =>
        (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
      ∀ n, Time.Regular p.t (Slots E n)) :
    nativeActualOriginalAugmentedRow Q aY := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra B (E s) := fun s => nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (E s) := fun s =>
    (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
  letI : ∀ s, Algebra A (F s) := fun s => nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection V s) T'
  letI : ∀ s, Module B (F s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection V s) T'
  let d (n : ℕ) := delta (P.nonemptyRestrictions aX).asStrict.edges n
  let dB (n : ℕ) := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges n
  let dA (n : ℕ) := delta (Q.nonemptyRestrictions aY).asStrict.edges n
  let e (n : ℕ) := C.actualTimeCutCechEquiv P p hp n
  have oldExact (n : ℕ) : Function.Exact (d n) (d (n+1)) := by
    cases n with
    | zero => exact old.one
    | succ n => exact old.higher n
  have posB (n : ℕ) : Function.Exact (dB n) (dB (n+1)) :=
    actualCechExact_of_slot_squares (e n) (e (n+1)) (e (n+2))
      (Time.exact_cut (t := p.t) (oldExact n) (oldExact (n+1)) (regular (n+3)))
      (C.actualTimeCutCechEquiv_signed P Q p hp n)
      (C.actualTimeCutCechEquiv_signed P Q p hp (n+1))
  have values (n : ℕ) (x : Slots F n) : dA n x = dB n x := Q.delta_restrictScalar_same_value (B := B) aY n x
  have posA (n : ℕ) : Function.Exact (dA n) (dA (n+1)) := recast_pair (posB n) (values n) (values (n+1))
  have zero := Q.actualTargetAugmentation_exact_zero (B := B) aY cover overlap
  have targetZero : Function.Exact (nativeActualCechOriginalAugmentation T' V aY) (dA 0) := by
    intro x
    rw [values 0 x]
    exact zero.2 x
  exact ⟨zero.1, targetZero, posA 0, fun n => posA (n+1)⟩

#print axioms actualTimeCutTargetAugmented
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
