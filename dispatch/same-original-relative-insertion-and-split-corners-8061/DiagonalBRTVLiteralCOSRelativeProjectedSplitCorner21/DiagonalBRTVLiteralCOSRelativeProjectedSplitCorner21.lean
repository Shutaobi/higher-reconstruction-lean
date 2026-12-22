import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedCorner21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedSiteSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawPathRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeSplitBoundary21

/-! Each original split uses the same deterministic middle slot.
The projected product keeps the original outer endpoints including
the zero empty-block values. The signed whole split sum stays there. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedSplitSite_corner21 {i j : Slot.{0}}
    {w l r : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm))
    (hs : (l,r) ∈ splits w) :
    relativeProjectedSplitAt21 S K (l,r) ∈ relativeProjectedCorner21 S K i j := by
  obtain ⟨pl,pr⟩ := FiniteTw.Composable.relativeSplit_boundary21 (relativeRawIncidence21 S)
    (relativeRawPath_ofOld21 S p) hs
  have hl := relativeProjectedJ_left21 S K (relativeRawPath_toOld21 S pl)
  have hr := relativeProjectedJ_right21 S K (relativeRawPath_toOld21 S pr)
  have hprod : relativeProjectedJ21 S K l * relativeProjectedJ21 S K r ∈
      relativeProjectedCorner21 S K i j := by
    apply (relativeProjectedCorner_mem21 S K i j _).2
    constructor
    · rw [← mul_assoc,hl]
    · rw [mul_assoc,hr]
  rw [relativeProjectedSplitAt_read21]
  exact Submodule.smul_mem _ _ hprod

theorem relativeProjectedSplitSum_corner21 {i j : Slot.{0}}
    {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    ((splits w).map (relativeProjectedSplitAt21 S K)).sum ∈ relativeProjectedCorner21 S K i j := by
  apply relativeProjectedCorner_listSum21 S K i j
  intro z hz
  rcases List.mem_map.mp hz with ⟨⟨l,r⟩,hs,rfl⟩
  exact relativeProjectedSplitSite_corner21 S K p hs

#print axioms relativeProjectedSplitSite_corner21
#print axioms relativeProjectedSplitSum_corner21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
