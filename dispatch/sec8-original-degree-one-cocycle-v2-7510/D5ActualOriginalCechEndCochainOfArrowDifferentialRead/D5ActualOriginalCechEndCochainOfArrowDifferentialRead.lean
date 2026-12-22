import D5ActualOriginalCechEndCochainOfArrowFaceRead
import D5ActualMeetInsideEndValueAddHom
import D5ActualOriginalEndSheafTopPositiveCoh

/-! The actual signed cochain differential of the End cochain read
from an arrow, evaluated on an inside T section, is the original
same-T differential of the corresponding cochain of sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (F : T ⟶ nativeD5OriginalCechProductModuleSheaf K T 0)

theorem nativeD5OriginalCechEndCochainOfAugmentedArrow_differentialRead
    (s : Intersection 6 1) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ s.val) (z : chartSections V T) :
    let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
    nativeActualMeetSectionsIncl Ω V T
      (nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T
        (nativeD5OriginalEndSheafTopDifferential K T 0 (nativeD5OriginalCechEndCochainOfAugmentedArrow K T F) s) z) =
      nativeD5OriginalCechSectionDifferential K T V 0 (F.val.app (op V) z) s := by
  let E := nativeActualMeetEndModuleSheaf T
  let B := nativeD5OriginalCechWindow K ⊤ s.val
  let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
  let b := nativeD5OriginalCechEndCochainOfAugmentedArrow K T F
  let u : NativeD5OriginalCechSectionSlots K T V 0 := F.val.app (op V) z
  let H : End (nativeActualMeetCoefficientSheaf B T) →+ NativeD5OriginalCechSectionCoefficient K T V s.val :=
    (nativeActualMeetSectionsIncl Ω V T).toAddMonoidHom.comp (nativeActualMeetInsideEndValueAddHom B V h T z)
  let e (i : Face s.val) : End (nativeActualMeetCoefficientSheaf B T) :=
    (nativeD5OriginalCechCoefficientFace K E (Finset.erase_subset i.val s.val)).val.app (op ⊤) (b (face s i))
  let t (i : Face s.val) : NativeD5OriginalCechSectionCoefficient K T V s.val :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app (op V) (u (face s i))
  change H (nativeD5OriginalCechSectionDifferential K E ⊤ 0 b s) =
    nativeD5OriginalCechSectionDifferential K T V 0 u s
  calc
    _ = H (∑ i : Face s.val, sign s.val i.val • e i) :=
      congrArg (fun a => H a) (nativeD5OriginalCechSectionDifferential_apply K E ⊤ 0 b s)
    _ = ∑ i : Face s.val, sign s.val i.val • H (e i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul]
    _ = ∑ i : Face s.val, sign s.val i.val • t i := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun a : NativeD5OriginalCechSectionCoefficient K T V s.val => sign s.val i.val • a)
        (nativeD5OriginalCechEndCochainOfAugmentedArrow_faceRead K T F s i V h z)
    _ = _ := (nativeD5OriginalCechSectionDifferential_apply K T V 0 u s).symm

#print axioms nativeD5OriginalCechEndCochainOfAugmentedArrow_differentialRead
end HigherReconstruction.D5ActualAffine
end
