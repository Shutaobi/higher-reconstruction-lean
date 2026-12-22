import D5ActualOriginalSameUExtTwistOnPairs

/-! The twist is an actual linear map over the test open. The
scalar on its pair term is the restriction of that very scalar
to the literal original pair window. -/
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
variable (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalSameUExtTwistLinear :
    NativeD5OriginalCechSectionSlots K T V 0 →ₗ[chartRing V] NativeD5OriginalCechSectionSlots K T V 1 where
  toFun := nativeD5OriginalSameUExtTwist K T c V
  map_add' := by
    intro x y
    funext s
    let i := nativeD5OriginalSameUExtEarlierFace s
    let q := nativeD5OriginalCechSectionRestrictions K T V s.val i
    let W := nativeD5OriginalCechWindow K V s.val
    let e : NativeActualEndOnOpen T W :=
      nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) W
        (nativeD5OriginalSameUExtPairWindow_le K le_top s) T (nativeD5OriginalSameUExtPairEnd K T c s)
    change e (q (x (face s i) + y (face s i))) = e (q (x (face s i))) + e (q (y (face s i)))
    rw [map_add, map_add]
  map_smul' := by
    intro r y
    funext s
    let i := nativeD5OriginalSameUExtEarlierFace s
    let q := nativeD5OriginalCechSectionRestrictions K T V s.val i
    let W := nativeD5OriginalCechWindow K V s.val
    let e : NativeActualEndOnOpen T W :=
      nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) W
        (nativeD5OriginalSameUExtPairWindow_le K le_top s) T (nativeD5OriginalSameUExtPairEnd K T c s)
    let ρ : chartRing V →+* chartRing W :=
      ((literalSixChartScheme K).ringCatSheaf.val.map (homOfLE (show W ≤ V from inf_le_left)).op).hom
    let yW : chartSections W T := q (y (face s i))
    let b : chartRing W := ρ r
    change e (q (r • y (face s i))) = (b • e yW : chartSections W T)
    have hq : (q (r • y (face s i)) : chartSections W T) = (b • yW : chartSections W T) :=
      q.map_smul r (y (face s i))
    exact (congrArg (fun z : chartSections W T => e z) hq).trans (e.map_smul b yW)

theorem nativeD5OriginalSameUExtTwistLinear_apply (y : NativeD5OriginalCechSectionSlots K T V 0) :
    nativeD5OriginalSameUExtTwistLinear K T c V y = nativeD5OriginalSameUExtTwist K T c V y := rfl

#print axioms nativeD5OriginalSameUExtTwistLinear
end HigherReconstruction.D5ActualAffine
end
