import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawShiftLabels21

/-! The word-algebra map of exactly the already fixed degree-first
bijection of the actual selected labels. No new alphabet, discarded
word, ground ring change, or new grading is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeRawRenameLetters21 : Letters K S.labels.Label →ₗ[K] Letters K (Sigma (relativeRawDegreeIndex21 S)) :=
  Finsupp.lmapDomain K K (relativeRawLabelEquiv21 S)

def relativeRawRenameWords21 : Words K S.labels.Label →ₐ[K] Words K (Sigma (relativeRawDegreeIndex21 S)) :=
  diagonal (relativeRawRenameLetters21 S K)

theorem relativeRawRenameLetters_single21 (a : S.labels.Label) (r : K) :
    relativeRawRenameLetters21 S K (Finsupp.single a r) =
      Finsupp.single (relativeRawLabelEquiv21 S a) r := by
  rw [relativeRawRenameLetters21,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem relativeRawRenameWords_word21 (w : List S.labels.Label) :
    relativeRawRenameWords21 S K (word w) = word (w.map (relativeRawLabelEquiv21 S)) := by
  rw [relativeRawRenameWords21,diagonal_word]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,relativeRawRenameLetters_single21,letter_single,one_smul,ih,← word_append]
    rfl

theorem relativeRawRenameWords_letter21 (f : Letters K S.labels.Label) :
    relativeRawRenameWords21 S K (letter f) = letter (relativeRawRenameLetters21 S K f) :=
  diagonal_letter _ _

theorem relativeRawRename_degree21 (w : List S.labels.Label) :
    degree (susp (relativeRawDegreeIndex21 S)) (w.map (relativeRawLabelEquiv21 S)) =
      degree S.labels.degree w := by
  simp only [degree,List.map_map,Function.comp_def,relativeRawLabelEquiv_degree21]

theorem relativeRawOps_oldWord21 (m : Ops K S.labels.Label) (w : List S.labels.Label) :
    relativeRawOps21 S m (w.map (relativeRawLabelEquiv21 S)) = relativeRawRenameLetters21 S K (m w) := by
  have e : (w.map (relativeRawLabelEquiv21 S)).map (relativeRawLabelEquiv21 S).symm = w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [List.map_cons,Equiv.symm_apply_apply,ih]
  rw [relativeRawOps21,e,relativeRawRenameLetters21,Finsupp.lmapDomain_apply]

theorem relativeRawRename_preimage21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    (w.map (relativeRawLabelEquiv21 S).symm).map (relativeRawLabelEquiv21 S) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,Equiv.apply_symm_apply,ih]

#print axioms relativeRawRenameLetters_single21
#print axioms relativeRawRenameWords_word21
#print axioms relativeRawRenameWords_letter21
#print axioms relativeRawRename_degree21
#print axioms relativeRawOps_oldWord21
#print axioms relativeRawRename_preimage21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
