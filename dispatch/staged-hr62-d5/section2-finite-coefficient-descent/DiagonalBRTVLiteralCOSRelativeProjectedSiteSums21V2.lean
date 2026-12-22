import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedBlock21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNeighborCancel21

/-! Read the original relative projected derivative as the two original
ordered finite site sums. This is independent of which sites survive,
of a degenerate-word proof, and of any differential on the quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeProjectedInsertionAt21 (m : Ops K S.labels.Label)
    (site : ThreePieces (Sigma (relativeRawDegreeIndex21 S))) : RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K
    (insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) site))

def relativeProjectedSplitAt21 (pair : List (Sigma (relativeRawDegreeIndex21 S)) ×
    List (Sigma (relativeRawDegreeIndex21 S))) : RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (bareCobSplit21 K pair.1 pair.2)

theorem relativeProjectedSplitAt_read21 (l r : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeProjectedSplitAt21 S K (l,r) =
      koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) l + 1 - 1) •
        (relativeProjectedJ21 S K l * relativeProjectedJ21 S K r) := by
  simp only [relativeProjectedSplitAt21, bareCobSplit21, map_smul, map_mul, relativeProjectedJ21]

theorem relativeProjectedInsertionAt_single21 (m : Ops K S.labels.Label)
    (l c r : List (Sigma (relativeRawDegreeIndex21 S))) (a : Sigma (relativeRawDegreeIndex21 S))
    (t : K) (h : relativeRawOps21 S m c = Finsupp.single a t) :
    relativeProjectedInsertionAt21 S K m (l,c,r) =
      (koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) l) * t) •
        relativeProjectedJ21 S K ((l ++ [a]) ++ r) := by
  simp only [relativeProjectedInsertionAt21, cosInsertAt_single_coefficient21 _ l c r a t h,
    map_smul, bareCobOneBlockLinear_word21, relativeProjectedJ21]

theorem relativeProjectedRawD_siteSums21 (m : Ops K S.labels.Label)
    (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeNormalBlockMk21 S K
      (rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K w)) =
        ((insertionSites w).map (relativeProjectedInsertionAt21 S K m)).sum -
          ((splits w).map (relativeProjectedSplitAt21 S K)).sum := by
  let L : Words K (Sigma (relativeRawDegreeIndex21 S)) →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
    (relativeNormalBlockMk21 S K).toLinearMap.comp (bareCobOneBlockLinear21 K)
  have hi : relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K
      (insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (word w))) =
        ((insertionSites w).map (relativeProjectedInsertionAt21 S K m)).sum := by
    change L (insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (word w)) =
      ((insertionSites w).map (fun s => L
        (insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) s))).sum
    simp only [insertionBar_word, map_list_sum, List.map_map, Function.comp_def]
  have hs : relativeNormalBlockMk21 S K (rawCobSplitOperator21 K (relativeRawDegreeIndex21 S)
      (word w)) = ((splits w).map (relativeProjectedSplitAt21 S K)).sum := by
    change relativeNormalBlockMk21 S K (rawCobSplitOperator21 K (relativeRawDegreeIndex21 S)
        (word w)) = ((splits w).map
          (fun p => relativeNormalBlockMk21 S K (bareCobSplit21 K p.1 p.2))).sum
    simp only [rawCobSplitOperator_word21, map_list_sum, List.map_map, Function.comp_def]
  rw [← bareCobOneBlockLinear_word21, rawCobDifferential_oneBlock_word21, map_sub, hi, hs]

#print axioms relativeProjectedSplitAt_read21
#print axioms relativeProjectedInsertionAt_single21
#print axioms relativeProjectedRawD_siteSums21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
