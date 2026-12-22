import D5ActualWholeCentralSameOriginalCech

/-! Read the given actual time-cut unit on the old-indexed inverse
windows, without a second choice of section unit or a second affine
base-change law. Here the unit is η, not the resulting End map red. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5LiteralTimeCompletedWindow_eq_oldInverse (s : Finset (Fin 6)) :
    nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s =
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  rw [nativeAtlasFiniteIntersection_preimage]
  exact congrArg (fun A => nativeAtlasFiniteIntersection A s)
    (funext (nativeD5PublishedCompletedOrderedAtlas_old_inverse K c i hi))

theorem nativeD5LiteralTimeUnit_actualOldInverseAffine
    {T : (publishedIndependentCompleted K c i hi).Modules}
    {T' : (publishedCompletedCentralSurface K c i hi).Modules}
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    η.IsActualAffineBaseChange
      ((publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)) := by
  rw [← nativeD5LiteralTimeCompletedWindow_eq_oldInverse K c i hi s]
  exact hη s hs

#print axioms nativeD5LiteralTimeCompletedWindow_eq_oldInverse
#print axioms nativeD5LiteralTimeUnit_actualOldInverseAffine
end HigherReconstruction.D5ActualAffine
end
