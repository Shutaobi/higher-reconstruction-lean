import D5ActualRelativeSectionUnit
import D5ActualThreeAtlasFiniteFacesAffine

/-! Application guard for the ordinary affine pullback theorem
(Stacks Project 01I9) on the actual native six-covers. Only the
external theorem for the specified actual bundle and its unit is
an input. We check here that each source and each genuine inverse
open to which it is applied is affine. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u

def NativeActualHasSpec {X : Scheme.{u}} (W : X.Opens) : Prop :=
  ∃ R : CommRingCat.{u}, Nonempty (Spec R ≅ W.toScheme)

def NativeActualRelativeSectionUnit.AffineLocalTensorInput
    {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
    (η : NativeActualRelativeSectionUnit g T T') : Prop :=
  ∀ W : X.Opens, NativeActualHasSpec W → NativeActualHasSpec (g ⁻¹ᵁ W) →
    η.IsActualAffineBaseChange W

variable (K : Type u) [Field K] [CharZero K] (c : K)

theorem nativeD5ArcFiniteFace_actualInverse
    (s : Finset (Fin 6)) :
    originalSixArcToOld K c ⁻¹ᵁ nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s =
      nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s := by
  rw [nativeAtlasFiniteIntersection_preimage]
  exact congrArg (fun V : Fin 6 → (originalSixArcGlued K c).Opens => nativeAtlasFiniteIntersection V s)
    (funext (nativeD5ArcSixOrderedAtlas_inverse K c)).symm

theorem nativeD5FirstSixAffineUnit_fromAffineLocalTensor
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (η : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (h : η.AffineLocalTensorInput) (s : Finset (Fin 6)) (hs : s.Nonempty) :
    η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) := by
  apply h _ (nativeD5OriginalFiniteFace_hasSpec K s hs)
  rw [nativeD5ArcFiniteFace_actualInverse]
  exact nativeD5ArcFiniteFace_hasSpec K c s hs

variable (i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedFiniteFace_actualInverse
    (s : Finset (Fin 6)) :
    originalSixCompletedToArc K c i hi ⁻¹ᵁ nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s =
      nativeAtlasFiniteIntersection (nativeD5CompletedSixOrderedAtlas K c i hi) s := by
  rw [nativeAtlasFiniteIntersection_preimage]
  exact congrArg (fun V : Fin 6 → (originalSixCompletedGlued K c i hi).Opens => nativeAtlasFiniteIntersection V s)
    (funext (nativeD5CompletedSixOrderedAtlas_inverse K c i hi)).symm

theorem nativeD5CompletedSixAffineUnit_fromAffineLocalTensor
    (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (h : η.AffineLocalTensorInput) (s : Finset (Fin 6)) (hs : s.Nonempty) :
    η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s) := by
  apply h _ (nativeD5ArcFiniteFace_hasSpec K c s hs)
  rw [nativeD5CompletedFiniteFace_actualInverse]
  exact nativeD5CompletedFiniteFace_hasSpec K c i hi s hs

#print axioms nativeD5ArcFiniteFace_actualInverse
#print axioms nativeD5CompletedFiniteFace_actualInverse
#print axioms nativeD5FirstSixAffineUnit_fromAffineLocalTensor
#print axioms nativeD5CompletedSixAffineUnit_fromAffineLocalTensor
end HigherReconstruction.D5ActualAffine
end
