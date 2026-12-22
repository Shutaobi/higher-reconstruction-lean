import D5ActualMeetEndValueAtRestrictedSectionNaturality
import D5ActualMeetEndModuleSheaf
import D5ActualOriginalCechSectionRestrictionLinear

/-! The actual original End(T) coefficient at a face acts on the
restriction of a fixed section of the same T. Both actions on a
larger face agree by the genuine End and T restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechEndAction (s : Finset (Fin 6)) (z : chartSections V T) :
    NativeD5OriginalCechSectionCoefficient K (nativeActualMeetEndModuleSheaf T) V s →+
      NativeD5OriginalCechSectionCoefficient K T V s :=
  nativeActualMeetEndValueAtRestrictedSection V (nativeD5OriginalCechWindow K V s) inf_le_left T z

theorem nativeD5OriginalCechEndAction_face {s t : Finset (Fin 6)} (h : s ⊆ t) (z : chartSections V T)
    (f : NativeD5OriginalCechSectionCoefficient K (nativeActualMeetEndModuleSheaf T) V s) :
    (nativeD5OriginalCechCoefficientFace K T h).val.app (op V)
        (nativeD5OriginalCechEndAction K T V s z f) =
      nativeD5OriginalCechEndAction K T V t z
        ((nativeD5OriginalCechCoefficientFace K (nativeActualMeetEndModuleSheaf T) h).val.app (op V) f) := by
  let W := nativeD5OriginalCechWindow K V s
  let Z := nativeD5OriginalCechWindow K V t
  let S := nativeActualMeetEndModuleSheaf T
  let k : Z ≤ W := inf_le_inf le_rfl
    (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) h)
  let u := nativeD5OriginalCechEndAction K T V s z
  let v := nativeD5OriginalCechEndAction K T V t z
  have a := nativeD5OriginalCechCoefficientFace_sections K T h V (u f)
  have b := nativeD5OriginalCechCoefficientFace_sections K S h V f
  have e : (nativeD5OriginalCechCoefficientFace K S h).val.app (op V) f =
      nativeActualMeetEndRestrict W Z k T f :=
    b.trans (nativeActualMeetEndModuleSheaf_restrict T k f)
  calc
    _ = nativeActualSectionsRestriction W Z k T (u f) := a
    _ = v (nativeActualMeetEndRestrict W Z k T f) :=
      nativeActualMeetEndValueAtRestrictedSection_natural V W Z inf_le_left k T z f
    _ = _ := congrArg v e.symm

#print axioms nativeD5OriginalCechEndAction
#print axioms nativeD5OriginalCechEndAction_face
end HigherReconstruction.D5ActualAffine
end
