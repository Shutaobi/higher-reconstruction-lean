import HigherReconstruction.HRMarkedGraphSeamContext
import HigherReconstruction.HRMarkedGeneralCupTraceValues

/-!
# All contributions differentiating the inserted original seam

A unary face on the seam is zero. The two mixed binary faces
obtained by passing it through each literal arrow cancel. These
families are indexed by the exact original cut and slot traces;
their finite sums vanish for all arities. This does not assert
the remaining pure-face and exterior rearrangements.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z : S} {r : ℤ}
set_option maxHeartbeats 3100000
set_option maxRecDepth 7600

def auditPrismUnarySeamValue (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : C.pre.deg+C.tail.deg+r=n then
    -twist C.pre.deg (inside f (C.pre.map (left F)) (seam F C.middle).val
      ((C.tail.map F).map (right F)) (n:=n) (by simp only [deg_map]; omega))
  else 0

def auditPrismSeamAdjacentValue (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLiteralSlot L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : A.pre.deg+(A.gr-1+A.tail.deg)+r=n then
    -twist (A.pre.deg+(A.gr-1)) (collapse f (A.pre.map (left F))
      ((left F).push A.src A.dst A.gr A.arrow) (seam F A.src).val
      ((A.tail.map F).map (right F)) (n:=n) (by simp only [deg_map]; omega)) +
    -twist A.pre.deg (collapse f (A.pre.map (left F)) (seam F A.dst).val
      ((right F).push (F.obj A.src) (F.obj A.dst) A.gr (F.push A.src A.dst A.gr A.arrow))
      ((A.tail.map F).map (right F)) (n:=n) (by simp only [deg_map]; omega))
  else 0

theorem audit_prism_unary_seam_value_zero (f : TermsAt (glue F) r) (hf : Multilinear f)
    (n : ℤ) (C : AuditLiteralCut L x z) : auditPrismUnarySeamValue F f n C=0 := by
  unfold auditPrismUnarySeamValue
  by_cases E : C.pre.deg+C.tail.deg+r=n
  · rw [dif_pos E,audit_graph_seam_unary_face_zero F f hf,DiagonalEnriched.twist_zero,neg_zero]
  · rw [dif_neg E]

theorem audit_prism_seam_adjacent_value_zero (f : TermsAt (glue F) r)
    (n : ℤ) (A : AuditLiteralSlot L x z) : auditPrismSeamAdjacentValue F f n A=0 := by
  unfold auditPrismSeamAdjacentValue
  by_cases H : A.pre.deg+(A.gr-1+A.tail.deg)+r=n
  · rw [dif_pos H]
    have h : (A.pre.map (left F)).deg+(A.gr-1+(0-1+((A.tail.map F).map (right F)).deg))+r+1=n := by
      simp only [deg_map]
      omega
    have E := audit_graph_seam_adjacent_face_cancels F f (A.pre.map (left F)) A.arrow
      ((A.tail.map F).map (right F)) h
    simpa only [deg_map] using E
  · rw [dif_neg H]

private theorem auditListMapZero {A X : Type*} [AddMonoid X]
    (u : List A) (f : A → X) (H : ∀ a, f a=0) : (u.map f).sum=0 := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,List.sum_cons,H a,ih,zero_add]

theorem audit_prism_seam_only_faces_cancel (f : TermsAt (glue F) r) (hf : Multilinear f)
    (w : Walk L x z) (n : ℤ) :
    ((audit_literal_cut_trace (.nil z) w).map (auditPrismUnarySeamValue F f n)).sum +
      ((audit_literal_slot_trace (.nil z) w).map (auditPrismSeamAdjacentValue F f n)).sum = 0 := by
  rw [auditListMapZero _ _ (audit_prism_unary_seam_value_zero F f hf n),
    auditListMapZero _ _ (audit_prism_seam_adjacent_value_zero F f n),zero_add]

#print axioms audit_prism_unary_seam_value_zero
#print axioms audit_prism_seam_adjacent_value_zero
#print axioms audit_prism_seam_only_faces_cancel
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
