import D5ActualCechSameCoverGlobalHZero
import D5ActualCechExactFromSlotSquares
import D5ActualCechDeltaScalarRead

/-! After the first geometric pullback, the *actual* target augmented
Čech row itself is exact and can serve as input to the second flat
completion. Do not posit target positive exactness: take it from
the tensor of the original augmented row through the actual signed
slot comparisons, and use actual target sheaf gluing at degree zero. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

def nativeActualPositiveExactnessAfterTensor (W : Type u) [AddCommGroup W] [Module B W]
    (P : NativeActualCechLocalizedFaces U T) (aX : B →+* chartRing (⊤ : X.Opens)) : Prop :=
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule aX (nativeAtlasFiniteIntersection U s) T
  let r := (P.nonemptyRestrictions aX).asStrict.edges
  ∀ n, Function.Exact ((delta r n).lTensor W) ((delta r (n+1)).lTensor W)

theorem nativeActualPositiveExactnessAfterFirstTensor
    (W : Type u) [AddCommGroup W] [Module B W]
    (P : NativeActualCechLocalizedFaces U T)
    (augmented : nativeActualOriginalAugmentedRow P aX)
    (terms :
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ n, Module.Flat B (Positive m (NativeActualCechEndSlot U T) n)) :
    nativeActualPositiveExactnessAfterTensor W P aX := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  have row := pull W augmented (positive_bounded m (NativeActualCechEndSlot U T)) terms
  intro n
  cases n with
  | zero => exact row.one
  | succ n => exact row.higher n

namespace NativeActualCechPullbackData
theorem actualInverseAugmented_of_signed_tensor_exact
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (positiveTensor : nativeActualPositiveExactnessAfterTensor A P aX)
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t)) :
    nativeActualOriginalAugmentedRow Q aY := by
  let U' := nativeActualInverseAtlas g U
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra A (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' s) T'
  letI : ∀ s, Module B (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U' s) T'
  let j := nativeActualCechOriginalAugmentation T' U' aY
  let d (n : ℕ) := delta (P.nonemptyRestrictions aX).asStrict.edges n
  let dB (n : ℕ) := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges n
  let dA (n : ℕ) := delta (Q.nonemptyRestrictions aY).asStrict.edges n
  let e (n : ℕ) := actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) n
  have comm (n : ℕ) (x : A ⊗[B] Slots (NativeActualCechEndSlot U T) n) :
      e (n+1) ((d n).lTensor A x) = dB n (e n x) :=
    DFunLike.congr_fun (C.betaBaseLinear_actual_delta P Q n) x
  have posB (n : ℕ) : Function.Exact (dB n) (dB (n+1)) :=
    actualCechExact_of_slot_squares (e n) (e (n+1)) (e (n+2)) (positiveTensor n) (comm n) (comm (n+1))
  have values (n : ℕ) (x : Slots (NativeActualCechEndSlot U' T') n) : dA n x = dB n x :=
    Q.delta_restrictScalar_same_value (B:=B) aY n x
  have posA (n : ℕ) : Function.Exact (dA n) (dA (n+1)) :=
    recast_pair (posB n) (values n) (values (n+1))
  have zero := Q.actualTargetAugmentation_exact_zero (B:=B) aY (nativeActualInverseAtlas_cover g U cover) overlap
  have targetZero : Function.Exact j (dA 0) := by
    intro x
    rw [values 0 x]
    exact zero.2 x
  exact ⟨zero.1, targetZero, posA 0, fun n => posA (n+1)⟩

theorem actualInverseAugmented_after_first_tensor
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (augmented : nativeActualOriginalAugmentedRow P aX)
    (terms :
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ n, Module.Flat B (Positive m (NativeActualCechEndSlot U T) n))
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t)) :
    nativeActualOriginalAugmentedRow Q aY :=
  C.actualInverseAugmented_of_signed_tensor_exact P Q (nativeActualPositiveExactnessAfterFirstTensor A P augmented terms) cover overlap

#print axioms nativeActualPositiveExactnessAfterFirstTensor
#print axioms actualInverseAugmented_of_signed_tensor_exact
#print axioms actualInverseAugmented_after_first_tensor
end NativeActualCechPullbackData
end HigherReconstruction.D5ActualAffine
end
