import D5ActualOriginalCechEndActionFace
import D5ActualOriginalCechSectionDifferential

/-! Applying an original End(T) cochain to the restrictions of one
fixed T section commutes with the signed original differential.
It does not give a coboundary on an arbitrary open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechEndActionSlots (n : ℕ) (z : chartSections V T)
    (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V n) :
    NativeD5OriginalCechSectionSlots K T V n :=
  fun s => nativeD5OriginalCechEndAction K T V s.val z (b s)

theorem nativeD5OriginalCechEndAction_differential (n : ℕ) (z : chartSections V T)
    (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V n) :
    nativeD5OriginalCechSectionDifferential K T V n (nativeD5OriginalCechEndActionSlots K T V n z b) =
      nativeD5OriginalCechEndActionSlots K T V (n + 1) z
        (nativeD5OriginalCechSectionDifferential K (nativeActualMeetEndModuleSheaf T) V n b) := by
  funext s
  let E := nativeActualMeetEndModuleSheaf T
  let F := nativeD5OriginalCechEndAction K T V s.val z
  let e (i : Face s.val) : NativeD5OriginalCechSectionCoefficient K E V s.val :=
    (nativeD5OriginalCechCoefficientFace K E (Finset.erase_subset i.val s.val)).val.app (op V) (b (face s i))
  let f (i : Face s.val) : NativeD5OriginalCechSectionCoefficient K T V s.val :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app
      (op V) (nativeD5OriginalCechEndActionSlots K T V n z b (face s i))
  have h (i : Face s.val) : f i = F (e i) :=
    nativeD5OriginalCechEndAction_face K T V (Finset.erase_subset i.val s.val) z (b (face s i))
  calc
    _ = ∑ i : Face s.val, sign s.val i.val • f i :=
      nativeD5OriginalCechSectionDifferential_apply K T V n (nativeD5OriginalCechEndActionSlots K T V n z b) s
    _ = ∑ i : Face s.val, sign s.val i.val • F (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i]
    _ = F (∑ i : Face s.val, sign s.val i.val • e i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (map_zsmul F (e i) (sign s.val i.val)).symm
    _ = _ := congrArg (fun a => F a) (nativeD5OriginalCechSectionDifferential_apply K E V n b s).symm

#print axioms nativeD5OriginalCechEndActionSlots
#print axioms nativeD5OriginalCechEndAction_differential
end HigherReconstruction.D5ActualAffine
end
