import HigherReconstruction.HRMarkedGeneralCupCutMember
import HigherReconstruction.DiagonalGraphSeam

/-!
# The one-seam prism on the original ordered cut trace

At each literal cut of a word in L, map its right suffix by F,
insert exactly the actual mixed seam, and leave its left prefix
literal. The sign is minus the sign of the actual prefix degree.
Every member of the trace is used at its exact degree. This
constructs the prism cochain, without assuming an all-word
differential identity for it.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {p r n : ℤ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800

def auditSeamAtCut (C : AuditLiteralCut L x y) :
    Walk (glue F) (.inr (F.obj x)) (.inl y) :=
  (C.pre.map (left F)).append (.cons (seam F C.middle).val ((C.tail.map F).map (right F)))

theorem audit_seam_at_cut_weight (C : AuditLiteralCut L x y) :
    (auditSeamAtCut F C).deg=C.pre.deg+C.tail.deg-1 := by
  unfold auditSeamAtCut
  rw [deg_append,deg_cons,deg_map,deg_map,deg_map]
  omega

def auditSeamPrismPiece (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x y) :
    (M.hom (F.obj x) (F.obj y)).X n :=
  if e : C.pre.deg+C.tail.deg-1+r=n then
    -twist C.pre.deg (f (auditSeamAtCut F C) (n:=n) (by rw [audit_seam_at_cut_weight]; omega))
  else 0

def auditSeamPrism (f : TermsAt (glue F) r) (w : Walk L x y) (n : ℤ) :
    (M.hom (F.obj x) (F.obj y)).X n :=
  ((audit_literal_cut_trace (.nil y) w).map (auditSeamPrismPiece F f n)).sum

theorem audit_seam_prism_accepts_each_actual_cut (f : TermsAt (glue F) r)
    (w : Walk L x y) (h : w.deg+(r-1)=n) (C : AuditLiteralCut L x y)
    (hm : C ∈ audit_literal_cut_trace (.nil y) w) :
    auditSeamPrismPiece F f n C =
      -twist C.pre.deg (f (auditSeamAtCut F C) (n:=n)
        (by
          have e := audit_literal_cut_trace_weight (.nil y) w C hm
          rw [deg_nil,zero_add] at e
          rw [audit_seam_at_cut_weight,e]
          omega)) := by
  have E := audit_literal_cut_trace_weight (.nil y) w C hm
  rw [deg_nil,zero_add] at E
  have H : C.pre.deg+C.tail.deg-1+r=n := by omega
  unfold auditSeamPrismPiece
  rw [dif_pos H]

theorem audit_seam_prism_empty (f : TermsAt (glue F) r) (x : S) :
    auditSeamPrism F f (.nil x) (r-1) =
      -f (Walk.cons (L:=glue F) (y:=.inr (F.obj x)) (z:=.inl x)
          (seam F x).val (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=r-1)
        (by rw [deg_cons,deg_nil]; omega) := by
  let C : AuditLiteralCut L x x := ⟨x,.nil x,.nil x⟩
  have H : C ∈ audit_literal_cut_trace (Walk.nil (L:=L) x) (.nil x) := by
    change C ∈ [C]
    exact List.mem_cons.mpr (Or.inl rfl)
  have h : (Walk.nil (L:=L) x).deg+(r-1)=r-1 := by rw [deg_nil,zero_add]
  change auditSeamPrismPiece F f (r-1) C+0 = _
  rw [add_zero,audit_seam_prism_accepts_each_actual_cut F f (.nil x) h C H]
  change -twist 0 (f (Walk.cons (L:=glue F) (y:=.inr (F.obj x)) (z:=.inl x)
          (seam F x).val (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=r-1) _) = _
  simp [twist]

#print axioms audit_seam_at_cut_weight
#print axioms audit_seam_prism_accepts_each_actual_cut
#print axioms audit_seam_prism_empty
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
