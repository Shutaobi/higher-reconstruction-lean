import D5ActualWholeCentralSameOriginalCech

/-! The original zero-Cartan atlas and its whole central inverse
windows retain the same finite ordered intersections. The given
zero-to-central unit is unchanged when its affine read is used in
row two of the original whole-central diagram. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5IndependentOldZeroWindow_eq_oldInverse (s : Finset (Fin 6)) :
    nativeAtlasFiniteIntersection (nativeD5IndependentOldZeroOrderedAtlas K) s =
      (independentOldZeroCartanToOld K) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  rw [nativeAtlasFiniteIntersection_preimage]
  exact congrArg (fun A => nativeAtlasFiniteIntersection A s)
    (funext (nativeD5IndependentOldZeroOrderedAtlas_inverse K))

variable (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCentralWindow_eq_oldZeroThenOldInverse (s : Finset (Fin 6)) :
    nativeAtlasFiniteIntersection (nativeD5PublishedCentralOrderedAtlas K c i hi) s =
      (publishedWholeCentralToOldZero K c i hi) ⁻¹ᵁ
        ((independentOldZeroCartanToOld K) ⁻¹ᵁ
          (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)) :=
  (nativeD5PublishedCentralIntersection_oldZero_inverse K c i hi s).trans
    (congrArg (fun W : (independentOldZeroCartanScheme K).Opens =>
      (publishedWholeCentralToOldZero K c i hi) ⁻¹ᵁ W)
      (nativeD5IndependentOldZeroWindow_eq_oldInverse K s))

theorem nativeD5PublishedZeroToCentralUnit_actualOldInverseAffine
    {U₀ : (independentOldZeroCartanScheme K).Modules}
    {V₀ : (publishedCompletedCentralSurface K c i hi).Modules}
    (η : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀)
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5IndependentOldZeroOrderedAtlas K) s))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    η.IsActualAffineBaseChange
      ((independentOldZeroCartanToOld K) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)) := by
  rw [← nativeD5IndependentOldZeroWindow_eq_oldInverse K s]
  exact hη s hs

#print axioms nativeD5IndependentOldZeroWindow_eq_oldInverse
#print axioms nativeD5PublishedCentralWindow_eq_oldZeroThenOldInverse
#print axioms nativeD5PublishedZeroToCentralUnit_actualOldInverseAffine
end HigherReconstruction.D5ActualAffine
end
