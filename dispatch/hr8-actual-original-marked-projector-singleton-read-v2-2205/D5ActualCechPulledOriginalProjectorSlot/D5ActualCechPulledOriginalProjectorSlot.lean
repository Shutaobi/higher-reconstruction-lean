import D5ActualCechSameCoverHZeroWithRead
import D5ActualCechPullbackFromAffineUnit
import D5ActualRelativePullbackProjectorAffine

/-! The pulled global e₀ is the actual image under the augmented H⁰ map.
On each literal inverse singleton of the ordered atlas, read it as
the already determined pulled j followed, in the endomorphism order,
by the uniquely lifted original p. No target e₀ or target global p is
an input to this readback. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')
variable (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
variable (sq : ∀ s : Finset (Fin m), s.Nonempty →
  NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
variable {P : NativeActualCechLocalizedFaces U T}

theorem pulledOriginalProjector_reads_actual_slot
    (H : NativeActualGlobalHZeroWithRead (NativeActualCechPullbackData.ofAffineUnit η h sq) P)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (mark : p ≫ j = e₀) (s : Intersection m 0) :
    let W := nativeActualCechZeroOpen U s
    let W' := nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    evalLinear W' T' (H.ringIso ((1 : A) ⊗ₜ[B] e₀)) =
      nativeActualEndOpenAlgebraCongr aY T'
        (nativeAtlasFiniteIntersection_preimage g U s.val)
        (((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))).hom.comp
          (η.pulledProjectionOnAffine W (h s.val (orderedCechIntersection_nonempty s)) p)) := by
  let C := NativeActualCechPullbackData.ofAffineUnit η h sq
  let U' := nativeActualInverseAtlas g U
  let W := nativeActualCechZeroOpen U s
  let W' := nativeActualCechZeroOpen U' s
  let hs := orderedCechIntersection_nonempty s
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ t, Algebra B (NativeActualCechEndSlot U T t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U t) T
  letI : ∀ t, Algebra A (NativeActualCechEndSlot U' T' t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' t) T'
  have global := H.reads ((1 : A) ⊗ₜ[B] e₀)
  rw [base_tmul] at global
  have slot := congrFun global s
  have beta := C.compareZeroAlgebra_tmul P (1 : A) (nativeActualCechOriginalAugmentation T U aX e₀) s
  have read : evalLinear W' T' (H.ringIso ((1 : A) ⊗ₜ[B] e₀)) =
      C.betaAlg P s.val hs ((1 : A) ⊗ₜ[B] evalLinear W T e₀) := slot.trans beta
  refine read.trans ?_
  change nativeActualEndOpenAlgebraCongr aY T' (nativeAtlasFiniteIntersection_preimage g U s.val)
    ((η.chartPullback W (h s.val hs)).actualOuterEndPullbackAlg (sq s.val hs) (P.fin s.val hs) (P.proj s.val hs)
      ((1 : A) ⊗ₜ[B] evalLinear W T e₀)) = _
  rw [η.chartPullback_reads_original_projector W (h s.val hs) (sq s.val hs) (P.fin s.val hs) (P.proj s.val hs)
    j p e₀ mark]

#print axioms pulledOriginalProjector_reads_actual_slot
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
