import D5ActualOriginalCechEndCochainOfAugmentedArrow
import D5ActualOriginalCechCoefficientFaceComposition

/-! One real deletion face of the cochain read from T → C⁰(T).
Its inside evaluation is precisely that same T coefficient face,
with the actual earlier/later restriction, before taking the sum. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (F : T ⟶ nativeD5OriginalCechProductModuleSheaf K T 0)

theorem nativeD5OriginalCechEndCochainOfAugmentedArrow_faceRead
    (s : Intersection 6 1) (i : Face s.val) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ s.val) (z : chartSections V T) :
    let E := nativeActualMeetEndModuleSheaf T
    let p := Finset.erase_subset i.val s.val
    let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
    nativeActualMeetSectionsIncl Ω V T
      (nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T
        ((nativeD5OriginalCechCoefficientFace K E p).val.app (op ⊤)
          (nativeD5OriginalCechEndCochainOfAugmentedArrow K T F (face s i))) z) =
      (nativeD5OriginalCechCoefficientFace K T p).val.app (op V)
        ((F.val.app (op V) z : NativeD5OriginalCechSectionSlots K T V 0) (face s i)) := by
  let E := nativeActualMeetEndModuleSheaf T
  let p := Finset.erase_subset i.val s.val
  let A := nativeD5OriginalCechWindow K ⊤ (s.val.erase i.val)
  let B := nativeD5OriginalCechWindow K ⊤ s.val
  let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
  let Ψ := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) (s.val.erase i.val)
  let k : B ≤ A := inf_le_inf le_rfl (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) p)
  let f := nativeD5OriginalCechEndCochainOfAugmentedArrow K T F (face s i)
  let x := nativeActualMeetInsideEndRead A V (h.trans k) T f z
  have q : (nativeD5OriginalCechCoefficientFace K E p).val.app (op ⊤) f =
      nativeActualMeetEndRestrict A B k T f :=
    (nativeD5OriginalCechCoefficientFace_sections K E p ⊤ f).trans
      (nativeActualMeetEndModuleSheaf_restrict T k f)
  have e := (congrArg (fun g => nativeActualMeetInsideEndRead B V h T g) q).trans
    (nativeActualMeetEndRestrict_insideRead A B V k h T f)
  calc
    _ = nativeActualMeetSectionsIncl Ω V T x :=
      congrArg (fun g : NativeActualEndOnOpen T V => nativeActualMeetSectionsIncl Ω V T (g z)) e
    _ = (nativeD5OriginalCechCoefficientFace K T p).val.app (op V) (nativeActualMeetSectionsIncl Ψ V T x) :=
      (nativeD5OriginalCechCoefficientFace_comp_augmentationLeg K T V p x).symm
    _ = _ := congrArg (fun y => (nativeD5OriginalCechCoefficientFace K T p).val.app (op V) y)
      (nativeD5OriginalCechEndCochainOfAugmentedArrow_read K T F (face s i) V (h.trans k) z)

#print axioms nativeD5OriginalCechEndCochainOfAugmentedArrow_faceRead
end HigherReconstruction.D5ActualAffine
end
