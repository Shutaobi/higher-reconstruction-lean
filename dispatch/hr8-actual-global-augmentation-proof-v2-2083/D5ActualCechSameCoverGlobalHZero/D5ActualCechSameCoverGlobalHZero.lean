import D5ActualCechSameCoverAugmentComparison
import D5ActualCechTargetAugmentationExact
import D5ActualCechInverseAtlasCover
import D5ActualCechHZeroTargetAlgebra

/-! The true global endomorphism algebra after a pullback is read
on the same actual inverse atlas. The first base tensor can be
nonflat; the second (completion) theorem uses flatness. Both still
require genuine affine ring/module pullback data on the actual
nonempty chart intersections and original augmented exactness. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

def nativeActualOriginalAugmentedRow
    (P : NativeActualCechLocalizedFaces U T) (aX : B →+* chartRing (⊤ : X.Opens)) : Prop :=
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  let r := (P.nonemptyRestrictions aX).asStrict.edges
  Augmented (nativeActualCechOriginalAugmentation T U aX).toLinearMap (delta r 0) (fun n => delta r (n+1))

namespace NativeActualCechPullbackData

def actualGlobalHZeroComparison
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T) : Prop :=
  let U' := nativeActualInverseAtlas g U
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra A (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' s) T'
  let i := nativeActualCechOriginalAugmentation T U aX
  let j := nativeActualCechOriginalAugmentation T' U' aY
  ∃ e : (A ⊗[B] End T) ≃ₐ[A] End T', ∀ x, j (e x) = C.compareZeroAlgebra P (base A i x)

theorem actualGlobalHZeroComparison_first_tensor
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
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
    C.actualGlobalHZeroComparison P := by
  let U' := nativeActualInverseAtlas g U
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra A (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' s) T'
  letI : ∀ s, Module B (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U' s) T'
  let j := nativeActualCechOriginalAugmentation T' U' aY
  let d' := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges 0
  have target := Q.actualTargetAugmentation_exact_zero (B:=B) aY (nativeActualInverseAtlas_cover g U cover) overlap
  exact actualHZeroAlgEquiv_of_first_tensor augmented
    (positive_bounded m (NativeActualCechEndSlot U T)) terms j d'
    (C.compareZeroAlgebra P) (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 1)
    target.1 target.2 (C.compareZeroAlgebra_signedSquare P Q)

theorem actualGlobalHZeroComparison_flat_completion [Module.Flat B A]
    (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (augmented : nativeActualOriginalAugmentedRow P aX)
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t)) :
    C.actualGlobalHZeroComparison P := by
  let U' := nativeActualInverseAtlas g U
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra A (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' s) T'
  letI : ∀ s, Module B (NativeActualCechEndSlot U' T' s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U' s) T'
  let j := nativeActualCechOriginalAugmentation T' U' aY
  let d' := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges 0
  have target := Q.actualTargetAugmentation_exact_zero (B:=B) aY (nativeActualInverseAtlas_cover g U cover) overlap
  exact actualHZeroAlgEquiv_of_flat_completion augmented j d'
    (C.compareZeroAlgebra P) (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) 1)
    target.1 target.2 (C.compareZeroAlgebra_signedSquare P Q)

#print axioms actualGlobalHZeroComparison_first_tensor
#print axioms actualGlobalHZeroComparison_flat_completion
end NativeActualCechPullbackData
end HigherReconstruction.D5ActualAffine
end
