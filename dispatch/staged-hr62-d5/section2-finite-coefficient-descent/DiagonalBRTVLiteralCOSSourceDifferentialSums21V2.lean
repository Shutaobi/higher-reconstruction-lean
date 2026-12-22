import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBoundaryCancel21

/-! The normalized source differential is the difference of the two
actual finite site sums. This uses the quotient projection, not a
differential supplied on an abstract target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def projectedCobInsertionAt21 (m : Ops k (Sigma J)) (s : ThreePieces (Sigma J)) :
    NormalizedBlockAlgebra21 k u :=
  projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m s)

def projectedCobSplitAt21 (s : List (Sigma J) × List (Sigma J)) :
    NormalizedBlockAlgebra21 k u :=
  normalizedBlockMk21 (k:=k) u (bareCobSplit21 k s.1 s.2)

theorem projectedCobBlockDifferential_siteSums21 (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    projectedCobBlockDifferential21 u m w =
      ((insertionSites w).map (projectedCobInsertionAt21 u m)).sum -
      ((splits w).map (projectedCobSplitAt21 (k:=k) u)).sum := by
  have h₁ : normalizedBlockMk21 (k:=k) u
      (bareCobOneBlockLinear21 k (insertionBar (susp J) m (word w))) =
      ((insertionSites w).map (projectedCobInsertionAt21 u m)).sum := by
    change projectedCobOneBlockLinear21 (k:=k) u (insertionBar (susp J) m (word w)) =
      ((insertionSites w).map (fun s => projectedCobOneBlockLinear21 (k:=k) u
        (insertAt (susp J) m s))).sum
    rw [insertionBar_word,map_list_sum,List.map_map]
    simp only [Function.comp_def]
  have h₂ : normalizedBlockMk21 (k:=k) u (((splits w).map fun p => bareCobSplit21 k p.1 p.2).sum) =
      ((splits w).map (projectedCobSplitAt21 (k:=k) u)).sum := by
    change _ = ((splits w).map (fun p => normalizedBlockMk21 (k:=k) u
      (bareCobSplit21 k p.1 p.2))).sum
    rw [map_list_sum,List.map_map]
    simp only [Function.comp_def]
  unfold projectedCobBlockDifferential21 bareCobBlockDifferential21
  rw [map_sub]
  exact congrArg₂ (fun a b : NormalizedBlockAlgebra21 k u => a-b) h₁ h₂

#print axioms projectedCobBlockDifferential_siteSums21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
