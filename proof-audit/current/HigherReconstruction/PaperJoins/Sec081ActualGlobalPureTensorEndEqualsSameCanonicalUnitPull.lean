import HigherReconstruction.PaperJoins.Sec081CanonicalOriginalKarEndPullAndFreeMark
import D5ActualCechSameCoverHZeroWithRead
import D5ActualCechPullbackFromAffineUnit
import D5ActualChartOuterBaseEndSectionRead

/-! The old pointed comparison is not a competing endomorphism
map. On each original inverse singleton the global H⁰ map's pure
tensor and the actual canonical pull of the same old endomorphism
agree on the same section unit. Affine base change and genuine
global augmentation identify the operators. No assumed equality
of the two End maps, and no flatness of the arc. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1350000
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y⟶X} {U : Fin m→X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B→+*chartRing (⊤ : X.Opens)} {aY : A→+*chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')
variable (h : ∀ s : Finset (Fin m),s.Nonempty→η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
variable (sq : ∀ s : Finset (Fin m),s.Nonempty→NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
variable {P : NativeActualCechLocalizedFaces U T}

theorem actualGlobalOriginalPureTensorEqualsCanonicalLift81
    (H : NativeActualGlobalHZeroWithRead (NativeActualCechPullbackData.ofAffineUnit η h sq) P)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (cover : (⨆ i,U i)=⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t))
    (hc : η.IsCanonicalPullbackUnit) (f : End T) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H.ringIso ((1:A)⊗ₜ[B]f)=η.originalCanonicalEndRingHom81 hc f := by
  let C := NativeActualCechPullbackData.ofAffineUnit η h sq
  let U' := nativeActualInverseAtlas g U
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ t, Algebra B (NativeActualCechEndSlot U T t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U t) T
  letI : ∀ t, Algebra A (NativeActualCechEndSlot U' T' t) := fun t =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection U' t) T'
  let f' := η.originalCanonicalEndRingHom81 hc f
  apply H.ringIso_one_tmul_of_actual_slot_read Q cover overlap f f'
  intro s
  let W := nativeActualCechZeroOpen U s
  let hs := orderedCechIntersection_nonempty s
  let inv := nativeAtlasFiniteIntersection_preimage g U s.val
  change nativeActualEndOpenAlgebraCongr aY T' inv
    ((η.chartPullback W (h s.val hs)).actualOuterEndPullbackAlg (sq s.val hs)
      (P.fin s.val hs) (P.proj s.val hs) ((1:A)⊗ₜ[B]evalLinear W T f)) =
      evalLinear (nativeActualCechZeroOpen U' s) T' f'
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g⁻¹ᵁ W) T') := Module.compHom (chartSections (g⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g⁻¹ᵁ W) T') := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have base : IsBaseChange D (η.sectionAt W) := h s.val hs
  have same :
      (η.chartPullback W (h s.val hs)).actualOuterEndPullbackAlg (sq s.val hs)
        (P.fin s.val hs) (P.proj s.val hs) ((1:A)⊗ₜ[B]evalLinear W T f) =
      evalLinear (g⁻¹ᵁ W) T' f' := by
    refine base.algHom_ext _ _ (fun x => ?_)
    change
      (η.chartPullback W (h s.val hs)).actualOuterEndPullbackAlg (sq s.val hs)
        (P.fin s.val hs) (P.proj s.val hs) ((1:A)⊗ₜ[B]evalLinear W T f)
        (((η.chartPullback W (h s.val hs)).sections) x) =
      evalLinear (g⁻¹ᵁ W) T' f' (η.nat.app (op W) x)
    exact ((η.chartPullback W (h s.val hs)).actualOuterEndPullbackAlg_tmul_one_reads_section
      (sq s.val hs) (P.fin s.val hs) (P.proj s.val hs) (evalLinear W T f) x).trans
      ((η.originalCanonicalLiftOfEnd_reads81 hc f W x).symm)
  rw [same]
  exact nativeActualEndOpenAlgebraCongr_eval aY T' inv f'

#print axioms actualGlobalOriginalPureTensorEqualsCanonicalLift81
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
