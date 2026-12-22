import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawInsertAtRename21
import HigherReconstruction.HHPrimitiveReindex

/-! On the original finite insertion list the old and degree-first
tables intertwine under the exact word rename. The old Cut.sites_map
is used only for the unchanged finite list, never as a substitute
cutoff table or chain map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawInsertionBar_rename21 (m : Ops K S.labels.Label) :
    (relativeRawRenameWords21 S K).toLinearMap.comp (insertionBar S.labels.degree m) =
      (insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m)).comp
        (relativeRawRenameWords21 S K).toLinearMap := by
  apply HHBarMap.ext_word
  intro w
  change relativeRawRenameWords21 S K (insertionBar S.labels.degree m (word w)) =
    insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m)
      (relativeRawRenameWords21 S K (word w))
  rw [relativeRawRenameWords_word21,insertionBar_word,insertionBar_word,
    HHPrimitive.Cut.sites_map,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,c,r⟩ _
  exact relativeRawInsertAt_rename21 S K m l c r

#print axioms relativeRawInsertionBar_rename21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
