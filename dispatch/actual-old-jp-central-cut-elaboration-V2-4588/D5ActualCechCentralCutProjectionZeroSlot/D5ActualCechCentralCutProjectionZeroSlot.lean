import D5ActualCechPulledOriginalProjectionZeroSlot
import D5ActualCechSameCoverZeroCutAlgebra

/-! The quotient's actual degree-zero comparison determines the
original marked projection on each central singleton. This does not
use flat base change or posit a global target projection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualGlobalHZeroWithRead
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')
variable (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
variable (sq : ∀ s : Finset (Fin m), s.Nonempty →
  NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
local notation "V" => nativeActualInverseAtlas g U
local notation "E" => NativeActualCechEndSlot U T

theorem actualCut_pulledOriginalProjectionOnZeroSlot_mark
    (P : NativeActualCechLocalizedFaces U T)
    (red : End T → End T')
    (readRed :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
      letI : ∀ s, Algebra B (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ x, nativeActualCechOriginalAugmentation T' V aY (red x) =
        (NativeActualCechPullbackData.ofAffineUnit η h sq).actualTimeCutZeroAlgHom P
          (nativeActualCechOriginalAugmentation T U aX x))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (mark : p ≫ j = e₀) (s : Intersection m 0) :
    let W' := nativeActualCechZeroOpen V s
    ∀ y : chartSections W' T',
      (η.pulledUnitInclusion j).val.app (op W') (pulledOriginalProjectionOnZeroSlot η h p s y) =
        evalLinear W' T' (red e₀) y := by
  let C := NativeActualCechPullbackData.ofAffineUnit η h sq
  let W := nativeActualCechZeroOpen U s
  let W' := nativeActualCechZeroOpen V s
  let hs := orderedCechIntersection_nonempty s
  let same : g ⁻¹ᵁ W = W' := nativeAtlasFiniteIntersection_preimage g U s.val
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ t, Algebra B (E t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U t) T
  letI : ∀ t, Algebra A (NativeActualCechEndSlot V T' t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection V t) T'
  letI : Algebra A (NativeActualEndOnOpen T' (g ⁻¹ᵁ W)) :=
    nativeActualEndOnOpenBaseAlgebra aY (g ⁻¹ᵁ W) T'
  letI : Algebra A (NativeActualEndOnOpen T' W') :=
    nativeActualEndOnOpenBaseAlgebra aY W' T'
  let q := η.pulledProjectionOnAffine W (h s.val hs) p
  have global := (readRed e₀).trans (C.actualTimeCutZeroAlgHom_read P (nativeActualCechOriginalAugmentation T U aX e₀))
  have slot := congrFun global s
  have beta := C.compareZeroAlgebra_tmul P (1 : A) (nativeActualCechOriginalAugmentation T U aX e₀) s
  have read : evalLinear W' T' (red e₀) =
      C.betaAlg P s.val hs ((1 : A) ⊗ₜ[B] evalLinear W T e₀) := slot.trans beta
  have hit : evalLinear W' T' (red e₀) =
      nativeActualEndOpenAlgebraCongr aY T' same
        (((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))).hom.comp q) := by
    refine read.trans ?_
    change nativeActualEndOpenAlgebraCongr aY T' same
      ((η.chartPullback W (h s.val hs)).actualOuterEndPullbackAlg (sq s.val hs)
        (P.fin s.val hs) (P.proj s.val hs) ((1 : A) ⊗ₜ[B] evalLinear W T e₀)) = _
    rw [η.chartPullback_reads_original_projector W (h s.val hs) (sq s.val hs)
      (P.fin s.val hs) (P.proj s.val hs) j p e₀ mark]
  have hp : ((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))).hom.comp q =
      evalLinear (g ⁻¹ᵁ W) T' (red e₀) := by
    apply (nativeActualEndOpenAlgebraCongr aY T' same).injective
    exact hit.symm.trans (nativeActualEndOpenAlgebraCongr_eval aY T' same (red e₀)).symm
  exact nativeActualScalarMapOpenCongr_mark same (η.pulledUnitInclusion j) (red e₀) q hp

#print axioms actualCut_pulledOriginalProjectionOnZeroSlot_mark
end HigherReconstruction.D5ActualAffine
end
