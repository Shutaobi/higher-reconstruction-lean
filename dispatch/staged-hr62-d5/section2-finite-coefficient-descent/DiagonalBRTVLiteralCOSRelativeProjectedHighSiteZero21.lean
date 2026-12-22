import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawHighUnitSites21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedSiteSums21

/-! Pointwise vanishing away from the actual chosen unit's two possible
neighbors. An untouched occurrence survives each grafted basis word;
here the actual high relation, not a singleton/global-unit relation,
kills it. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedJ_highUnit21 (i : Slot.{0}) (w : List (Sigma (relativeRawDegreeIndex21 S)))
    (hu : relativeRawUnitLetter21 S i ∈ w) (hn : 2 ≤ w.length) :
    relativeProjectedJ21 S K w = 0 := by
  have hw : w ≠ [] := by
    intro e
    subst w
    simp at hn
  rw [relativeProjectedJ_nonempty21 S K hw]
  exact (relativeNormalBlockMk_rel21 S K (.high i ⟨w,hw⟩ hu hn)).trans (map_zero _)

theorem relativeProjectedRetainedUnitGraft_zero21 (i : Slot.{0})
    (l r : List (Sigma (relativeRawDegreeIndex21 S))) (hu : relativeRawUnitLetter21 S i ∈ l++r)
    (z : Letters K (Sigma (relativeRawDegreeIndex21 S))) :
    relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K (word l * letter z * word r)) = 0 := by
  let F : Letters K (Sigma (relativeRawDegreeIndex21 S)) →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
    ((relativeNormalBlockMk21 S K).toLinearMap.comp (bareCobOneBlockLinear21 K)).comp
      ((BarMarked.rightMul (word r)).comp ((BarMarked.leftMul (word l)).comp letter))
  have e : F = 0 := by
    apply Finsupp.lhom_ext
    intro a t
    have ha : relativeRawUnitLetter21 S i ∈ ((l++[a])++r) := by
      rcases List.mem_append.mp hu with hl | hr
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hl)))
      · exact List.mem_append.mpr (Or.inr hr)
    have hn : 2 ≤ ((l++[a])++r).length := by
      cases l with
      | nil =>
        cases r with
        | nil => simp at hu
        | cons b r =>
          simp only [List.length_append,List.length_cons,List.length_nil]
          omega
      | cons b l =>
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
    have h₁ : F (Finsupp.single a (1:K)) = 0 := by
      change relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K
        (word l * letter (Finsupp.single a (1:K)) * word r)) = 0
      rw [letter_single, one_smul, ← word_append, ← word_append, bareCobOneBlockLinear_word21]
      exact relativeProjectedJ_highUnit21 S K i _ ha hn
    have h₂ : Finsupp.single a t = t • Finsupp.single a (1:K) := by
      rw [Finsupp.smul_single', mul_one]
    rw [h₂, map_smul, h₁, smul_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun e z

theorem relativeProjectedOutsideUnitInsertion_zero21 (m : Ops K S.labels.Label) (i : Slot.{0})
    (l c r : List (Sigma (relativeRawDegreeIndex21 S))) (hu : relativeRawUnitLetter21 S i ∈ l++r) :
    relativeProjectedInsertionAt21 S K m (l,c,r) = 0 := by
  rw [relativeProjectedInsertionAt21, insertAt, map_smul, map_smul,
    relativeProjectedRetainedUnitGraft_zero21 S K i l r hu, smul_zero]

theorem relativeProjectedNonBinaryUnitInsertion_zero21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (i : Slot.{0})
    (l c r : List (Sigma (relativeRawDegreeIndex21 S))) (hu : relativeRawUnitLetter21 S i ∈ c)
    (hn : c.length ≠ 2) : relativeProjectedInsertionAt21 S K m (l,c,r) = 0 := by
  rw [relativeProjectedInsertionAt21, insertAt, relativeRawOps_highUnit_zero21 S st i c hu hn]
  simp

theorem relativeProjectedSplitHighLeft_zero21 (i : Slot.{0})
    (l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (hu : relativeRawUnitLetter21 S i ∈ l) (hn : 2 ≤ l.length) :
    relativeProjectedSplitAt21 S K (l,r) = 0 := by
  rw [relativeProjectedSplitAt_read21, relativeProjectedJ_highUnit21 S K i l hu hn,
    zero_mul, smul_zero]

theorem relativeProjectedSplitHighRight_zero21 (i : Slot.{0})
    (l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (hu : relativeRawUnitLetter21 S i ∈ r) (hn : 2 ≤ r.length) :
    relativeProjectedSplitAt21 S K (l,r) = 0 := by
  rw [relativeProjectedSplitAt_read21, relativeProjectedJ_highUnit21 S K i r hu hn,
    mul_zero, smul_zero]

#print axioms relativeProjectedJ_highUnit21
#print axioms relativeProjectedRetainedUnitGraft_zero21
#print axioms relativeProjectedOutsideUnitInsertion_zero21
#print axioms relativeProjectedNonBinaryUnitInsertion_zero21
#print axioms relativeProjectedSplitHighLeft_zero21
#print axioms relativeProjectedSplitHighRight_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
