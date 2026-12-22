import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.HRMarkedGeneralCupCutLinear
import HigherReconstruction.HRMarkedGeneralCupOutputPiece

/-!
# Output differential on the complete original all-cut prism

For every surrounding prefix and suffix, the actual differential on
the mixed output can act before summing all valid seam cuts. For a
closed cochain it can thus be replaced by the original RHS on each
seamed word. This is the output half of the prism comparison only.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z : S} {r n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

def auditSeamPrismScan (f : TermsAt (glue F) r) (v : Walk L y z) (w : Walk L x y) (n : ℤ) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  ((audit_literal_cut_trace v w).map (auditSeamPrismPiece F f n)).sum

theorem audit_seam_prism_scan_cons (f : TermsAt (glue F) r)
    {d : S} {p : ℤ} (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d) (n : ℤ) :
    auditSeamPrismScan F f v (.cons a w) n =
      auditSeamPrismPiece F f n ⟨y,v,.cons a w⟩ +
        auditSeamPrismScan F f (v.append (.cons a (.nil d))) w n := rfl

theorem audit_seam_prism_piece_output_diff (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (n : ℤ) :
    (M.hom (F.obj x) (F.obj z)).d n (auditSeamPrismPiece F f n C) =
      auditSeamPrismPiece F (auditCupOutputDiff (k:=k) (L:=glue F) f) (n+1) C := by
  unfold auditSeamPrismPiece
  by_cases E : C.pre.deg+C.tail.deg-1+r=n
  · have E' : C.pre.deg+C.tail.deg-1+(r+1)=n+1 := by omega
    rw [dif_pos E,dif_pos E']
    have H : (auditSeamAtCut F C).deg+r=n := by rw [audit_seam_at_cut_weight]; omega
    change ((glue F).hom (.inr (F.obj x)) (.inl z)).d n
      (-twist C.pre.deg (f (auditSeamAtCut F C) H)) =
      -twist C.pre.deg (auditCupOutputDiff (k:=k) (L:=glue F) f (auditSeamAtCut F C)
        (n:=n+1) (by omega))
    rw [map_neg,twist_map,audit_cup_output_diff_at (k:=k) (L:=glue F) f (auditSeamAtCut F C) H]
  · have E' : ¬ C.pre.deg+C.tail.deg-1+(r+1)=n+1 := by omega
    rw [dif_neg E,dif_neg E',map_zero]

theorem audit_seam_prism_scan_output_diff (f : TermsAt (glue F) r)
    (v : Walk L y z) (w : Walk L x y) (n : ℤ) :
    (M.hom (F.obj x) (F.obj z)).d n (auditSeamPrismScan F f v w n) =
      auditSeamPrismScan F (auditCupOutputDiff (k:=k) (L:=glue F) f) v w (n+1) := by
  unfold auditSeamPrismScan
  exact (audit_literal_cut_fold_transport (audit_literal_cut_trace v w)
    (auditSeamPrismPiece F f n)
    (auditSeamPrismPiece F (auditCupOutputDiff (k:=k) (L:=glue F) f) (n+1))
    ((M.hom (F.obj x) (F.obj z)).d n) (map_zero _) (map_add _)
    (fun C _ => (audit_seam_prism_piece_output_diff F f C n).symm)).symm

theorem audit_seam_prism_output_diff (f : TermsAt (glue F) r)
    (w : Walk L x y) (n : ℤ) :
    (M.hom (F.obj x) (F.obj y)).d n (auditSeamPrism F f w n) =
      auditSeamPrism F (auditCupOutputDiff (k:=k) (L:=glue F) f) w (n+1) :=
  audit_seam_prism_scan_output_diff F f (.nil y) w n

#print axioms audit_seam_prism_scan_cons
#print axioms audit_seam_prism_piece_output_diff
#print axioms audit_seam_prism_scan_output_diff
#print axioms audit_seam_prism_output_diff
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
