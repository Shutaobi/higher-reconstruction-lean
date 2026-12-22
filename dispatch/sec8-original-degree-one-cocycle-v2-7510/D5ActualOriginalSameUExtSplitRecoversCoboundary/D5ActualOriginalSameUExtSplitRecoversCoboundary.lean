import D5ActualOriginalSameUExtSplittingFstEquation
import D5ActualOriginalCechEndCochainOfArrowDifferentialRead
import D5ActualOriginalSameUExtTwistInsidePairRead
import D5ActualMeetEndInsideSeparated

/-! A split of this actual extension yields a coboundary for
the same original End(T) cocycle. The proof compares both sides
on all opens inside each true original pair, using its exact face
reads. Existence of the split remains the separate theorem on U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExt_coboundary_of_actualSplitting
    (j : T ⟶ nativeD5OriginalSameUExtTwistedKernel K T c)
    (hj : j ≫ nativeD5OriginalSameUExtQuotient K T c = 𝟙 T) :
    ∃ b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 0,
      nativeD5OriginalEndSheafTopDifferential K T 0 b = c := by
  let F := j ≫ nativeD5OriginalSameUExtTwistedKernel_fst K T c
  let b := nativeD5OriginalCechEndCochainOfAugmentedArrow K T F
  refine ⟨b, ?_⟩
  funext s
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
  let e : End (nativeActualMeetCoefficientSheaf W T) := nativeD5OriginalEndSheafTopDifferential K T 0 b s
  let f : End (nativeActualMeetCoefficientSheaf W T) := c s
  change e = f
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V h
  apply LinearMap.ext
  intro z
  let k : V ≤ Ω := h.trans inf_le_right
  apply (nativeActualMeetSectionsInsideEquiv Ω V k T).injective
  simp only [nativeActualMeetSectionsInsideEquiv_apply]
  have he : nativeD5OriginalCechSectionDifferential K T V 0 (F.val.app (op V) z) s =
      nativeD5OriginalSameUExtTwist K T c V (nativeD5OriginalCechSectionAugmentation K T V z) s :=
    congrArg (fun a : T ⟶ nativeD5OriginalCechProductModuleSheaf K T 1 =>
      (a.val.app (op V) z : NativeD5OriginalCechSectionSlots K T V 1) s)
      (nativeD5OriginalSameUExtSplitting_fstEquation K T c j hj)
  exact (nativeD5OriginalCechEndCochainOfAugmentedArrow_differentialRead K T F s V h z).trans
    (he.trans (nativeD5OriginalSameUExtTwist_insidePairRead K T c s V h z))

#print axioms nativeD5OriginalSameUExt_coboundary_of_actualSplitting
end HigherReconstruction.D5ActualAffine
end
