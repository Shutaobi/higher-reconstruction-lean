import D5ActualOriginalCechEndActionTopMorph
import D5ActualOriginalSameUExtSplitOfFirstCoordinate
import D5ActualOriginalSameUExtTwistOnAugmentation
import D5ActualOriginalCechSectionMapsOpenNaturality
import D5ActualOriginalEndSheafTopPositiveCoh

/-! A primitive for the exact original signed End cocycle produces
a section of the very same ordinary quotient, via the action of the
primitive on the original T. This is a split of a sheaf morphism,
not just liftability of individual sections. -/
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
variable (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 0)
variable (hb : nativeD5OriginalEndSheafTopDifferential K T 0 b = c)

include hb

theorem nativeD5OriginalSameUExt_firstCoordinate_of_coboundary :
    nativeD5OriginalCechEndActionTopMorph K T 0 b ≫ nativeD5OriginalCechModuleDifferential K T 0 =
      nativeD5OriginalCechModuleAugmentation K T ≫ nativeD5OriginalSameUExtTwistMorph K T c := by
  apply SheafOfModules.hom_ext
  ext V : 2
  apply LinearMap.ext
  intro x
  let W := V.unop
  let z : chartSections W T := x
  let E := nativeActualMeetEndModuleSheaf T
  let l : W ≤ ⊤ := le_top
  let bW := nativeD5OriginalCechSectionOpenRestriction K E l 0 b
  let cW := nativeD5OriginalCechSectionOpenRestriction K E l 1 c
  have hbW : nativeD5OriginalCechSectionDifferential K E W 0 bW = cW :=
    (nativeD5OriginalCechSectionDifferential_openRestriction K E l 0 b).symm.trans
      (congrArg (fun a => nativeD5OriginalCechSectionOpenRestriction K E l 1 a) hb)
  change nativeD5OriginalCechSectionDifferential K T W 0
      (nativeD5OriginalCechEndActionSlots K T W 0 z bW) =
    nativeD5OriginalSameUExtTwist K T c W (nativeD5OriginalCechSectionAugmentation K T W z)
  exact (nativeD5OriginalCechEndAction_differential K T W 0 z bW).trans
    ((congrArg (fun f => nativeD5OriginalCechEndActionSlots K T W 1 z f) hbW).trans
      (funext (fun s => (nativeD5OriginalSameUExtTwist_onAugmentation K T W c z s).symm)))

theorem nativeD5OriginalSameUExt_split_of_coboundary :
    ∃ k : T ⟶ nativeD5OriginalSameUExtTwistedKernel K T c,
      k ≫ nativeD5OriginalSameUExtQuotient K T c = 𝟙 T :=
  nativeD5OriginalSameUExt_split_of_firstCoordinate K T c
    (nativeD5OriginalCechEndActionTopMorph K T 0 b)
    (nativeD5OriginalSameUExt_firstCoordinate_of_coboundary K T c b hb)

#print axioms nativeD5OriginalSameUExt_firstCoordinate_of_coboundary
#print axioms nativeD5OriginalSameUExt_split_of_coboundary
end HigherReconstruction.D5ActualAffine
end
