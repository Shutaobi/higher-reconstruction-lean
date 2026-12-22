import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawWordRename21

/-! One original insertion site under the same selected label rename.
The old suspended prefix degree, hence its exact Koszul sign, is
unchanged. This does not use the finite site list or any square. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawInsertAt_rename21 (m : Ops K S.labels.Label) (l c r : List S.labels.Label) :
    relativeRawRenameWords21 S K (insertAt S.labels.degree m (l,c,r)) =
      insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m)
        (l.map (relativeRawLabelEquiv21 S),c.map (relativeRawLabelEquiv21 S),r.map (relativeRawLabelEquiv21 S)) := by
  change relativeRawRenameWords21 S K (koszulSign K (degree S.labels.degree l) •
      (word l * letter (m c) * word r)) =
    koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) (l.map (relativeRawLabelEquiv21 S))) •
      (word (l.map (relativeRawLabelEquiv21 S)) * letter (relativeRawOps21 S m (c.map (relativeRawLabelEquiv21 S))) * word (r.map (relativeRawLabelEquiv21 S)))
  simp only [map_smul,map_mul,relativeRawRenameWords_word21,relativeRawRenameWords_letter21,
    relativeRawRename_degree21,relativeRawOps_oldWord21]

#print axioms relativeRawInsertAt_rename21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
