import D5ActualWholeCentralOriginalAffineWindows
import D5ActualRelativeAffineStacks01I9Applicability
import D5ActualRelativeAffineUnitAlongComposite

/-! Row three of the actual old/zero/completed/central comparison:
compose the two given section units over the actual intermediate
independent affine arc. No comparison for a separately chosen
old-to-completed unit, or new exactness, is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5PublishedArcInverseOriginalFiniteSpec
    (A : NativeActualStacks01SDAffineBaseChange.{u}) (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualSpecOpenPresentation
      ((publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)) :=
  A.onSpecSquare _ _ _ _ (publishedIndependentArc_isPullback K c i hi) _
    (nativeD5IndependentOldFiniteSpec K s hs)

theorem nativeD5PublishedOldToCompleted_affine_of_sameStageReads
    {U : (independentOldRawScheme K).Modules}
    {U₁ : (publishedIndependentArc K c i hi).Modules}
    {T : (publishedIndependentCompleted K c i hi).Modules}
    (ηa : NativeActualRelativeSectionUnit (publishedIndependentArcToOld K c i hi) U U₁)
    (ηc : NativeActualRelativeSectionUnit (publishedIndependentCompletedToArc K c i hi) U₁ T)
    (s : Finset (Fin 6))
    (ha : ηa.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s))
    (hc : ηc.IsActualAffineBaseChange
      ((publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s))) :
    (ηa.alongComposite ηc).IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) :=
  ηa.alongComposite_isActualAffineBaseChange ηc _ ha hc

theorem nativeD5PublishedOldToCompleted_affine_of_sameChosenUnits
    {U : (independentOldRawScheme K).Modules}
    {U₁ : (publishedIndependentArc K c i hi).Modules}
    {T : (publishedIndependentCompleted K c i hi).Modules}
    (A : NativeActualStacks01SDAffineBaseChange.{u})
    (ηa : NativeActualRelativeSectionUnit (publishedIndependentArcToOld K c i hi) U U₁)
    (ηc : NativeActualRelativeSectionUnit (publishedIndependentCompletedToArc K c i hi) U₁ T)
    (ha : NativeActualStacks01I9ForChosenUnit ηa)
    (hc : NativeActualStacks01I9ForChosenUnit ηc)
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    (ηa.alongComposite ηc).IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  let W := nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s
  let A₀ : NativeActualSpecOpenPresentation W := nativeD5IndependentOldFiniteSpec K s hs
  let A₁ : NativeActualSpecOpenPresentation ((publishedIndependentArcToOld K c i hi) ⁻¹ᵁ W) :=
    nativeD5PublishedArcInverseOriginalFiniteSpec K c i hi A s hs
  let A₂ : NativeActualSpecOpenPresentation
      ((publishedIndependentCompletedToArc K c i hi) ⁻¹ᵁ ((publishedIndependentArcToOld K c i hi) ⁻¹ᵁ W)) :=
    A.onSpecSquare _ _ _ _ (publishedIndependentCompleted_isPullback K c i hi) _ A₁
  exact nativeD5PublishedOldToCompleted_affine_of_sameStageReads K c i hi ηa ηc s
    (ha.affineBaseChange W A₀ A₁) (hc.affineBaseChange _ A₁ A₂)

#print axioms nativeD5PublishedArcInverseOriginalFiniteSpec
#print axioms nativeD5PublishedOldToCompleted_affine_of_sameStageReads
#print axioms nativeD5PublishedOldToCompleted_affine_of_sameChosenUnits
end HigherReconstruction.D5ActualAffine
end
