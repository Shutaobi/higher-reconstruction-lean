import HigherReconstruction.HRMarkedGraphPrismUnary
import HigherReconstruction.HRMarkedGraphPrismCutSplit
import HigherReconstruction.HRMarkedGeneralCupInputEventJoin
import HigherReconstruction.HRMarkedGeneralCupCutLinear
import HigherReconstruction.HRMarkedRelativeWalkFaces

/-!
# Exact unary rows of the original all-cut graph homotopy

Use only the ordered earlier/later cut lists of the same
differentiated word. At each summand the coefficient is the true
unary face of the seamed original word. This invokes the existing
literal cup event interchange as a finite enumeration only, not
any cup operation or new assumption on the graph.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d : S} {r n : ℤ}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200

def auditPrismLeftUnaryEvent (f : TermsAt (glue F) r) (n : ℤ)
    (A : AuditLeftCupEvent L x z) : (M.hom (F.obj x) (F.obj z)).X n :=
  if H : A.before.deg+(A.gr-1+A.leftTail.deg+A.right.deg)+r=n then
    -twist (A.before.deg+(A.gr-1+A.leftTail.deg))
      (inside f (A.before.map (left F)) ((left F).push A.beforeObj A.afterObj A.gr A.marked)
        (auditSeamAtCut F (⟨A.cutObj,A.leftTail,A.right⟩ : AuditLiteralCut L x A.beforeObj))
        (n:=n) (by
          rw [deg_map,audit_seam_at_cut_weight]
          change A.before.deg+(A.gr-1+(A.leftTail.deg+A.right.deg-1))+r+1=n
          omega))
  else 0

def auditPrismRightUnaryEvent (f : TermsAt (glue F) r) (n : ℤ)
    (A : AuditRightCupEvent L x z) : (M.hom (F.obj x) (F.obj z)).X n :=
  if H : A.left.deg+A.rightPrefix.deg+(A.gr-1+A.rightTail.deg)+r=n then
    -twist A.left.deg
      (inside f (auditSeamAtCut F (⟨A.cutObj,A.left,A.rightPrefix⟩ : AuditLiteralCut L A.afterObj z))
        ((right F).push (F.obj A.beforeObj) (F.obj A.afterObj) A.gr
          (F.push A.beforeObj A.afterObj A.gr A.marked))
        ((A.rightTail.map F).map (right F)) (n:=n)
        (by simp only [audit_seam_at_cut_weight,deg_map]; omega))
  else 0

theorem audit_prism_cut_append_right_word (C : AuditLiteralCut L d z) (u : Walk L x d) :
    auditSeamAtCut F (C.after u) =
      (auditSeamAtCut F C).append ((u.map F).map (right F)) := by
  simp only [AuditLiteralCut.after,auditSeamAtCut,map_append,audit_cup_slot_append_assoc,append_cons]

theorem audit_prism_cut_prepend_left_word (C : AuditLiteralCut L x y) (v : Walk L y z) :
    auditSeamAtCut F (C.withFixedPrefix v) = (v.map (left F)).append (auditSeamAtCut F C) := by
  simp only [AuditLiteralCut.withFixedPrefix,auditSeamAtCut,map_append,audit_cup_slot_append_assoc]

theorem audit_prism_left_unary_event_changed_read (f : TermsAt (glue F) r)
    (A : AuditLiteralSlot L x z) (C : AuditLiteralCut L x A.src)
    (hA : A.pre.deg+(A.gr-1+A.tail.deg)+r=n) (hC : C.pre.deg+C.tail.deg=A.tail.deg) :
    auditPrismLeftUnaryEvent F f n (A.withLaterCut C) =
      -twist (A.pre.deg+(r-1)) (auditSeamPrismPiece F f n
        (C.withFixedPrefix (A.pre.append (.cons ((L.hom A.src A.dst).d A.gr A.arrow) (.nil A.src))))) := by
  let a := (L.hom A.src A.dst).d A.gr A.arrow
  let V := A.pre.append (.cons a (.nil A.src))
  let B := C.withFixedPrefix V
  have hg : A.pre.deg+(A.gr-1+C.pre.deg+C.tail.deg)+r=n := by omega
  have hd : B.pre.deg=A.pre.deg+(A.gr+1-1+C.pre.deg) := by
    change (V.append C.pre).deg=_
    dsimp only [V]
    rw [deg_append,deg_append,deg_cons,deg_nil]
    omega
  have hu : B.pre.deg+B.tail.deg-1+r=n := by rw [hd]; change _+C.tail.deg-1+r=n; omega
  have W : auditSeamAtCut F B =
      (A.pre.map (left F)).append (.cons ((left F).push A.src A.dst (A.gr+1) a) (auditSeamAtCut F C)) := by
    rw [audit_prism_cut_prepend_left_word]
    dsimp only [V]
    simp only [map_append,map_cons,map_nil,audit_cup_slot_append_assoc,append_cons,append_nil]
  unfold auditPrismLeftUnaryEvent
  change (if H : A.pre.deg+(A.gr-1+C.pre.deg+C.tail.deg)+r=n then _ else 0) =
    -twist (A.pre.deg+(r-1)) (auditSeamPrismPiece F f n B)
  rw [dif_pos hg]
  simp only [AuditLiteralSlot.withLaterCut]
  rw [audit_original_prism_unary_left F f A.pre A.arrow C.pre C.tail hg]
  unfold auditSeamPrismPiece
  rw [dif_pos hu,hd]
  exact congrArg (fun x => -twist (A.pre.deg+(r-1)) (-twist (A.pre.deg+(A.gr+1-1+C.pre.deg)) x))
    (term_congr f W.symm)

theorem audit_prism_right_unary_event_changed_read (f : TermsAt (glue F) r)
    (A : AuditLiteralSlot L x z) (C : AuditLiteralCut L A.dst z)
    (hA : A.pre.deg+(A.gr-1+A.tail.deg)+r=n) (hC : C.pre.deg+C.tail.deg=A.pre.deg) :
    auditPrismRightUnaryEvent F f n (A.withEarlierCut C) =
      -twist (A.pre.deg+(r-1)) (auditSeamPrismPiece F f n
        (C.after (.cons ((L.hom A.src A.dst).d A.gr A.arrow) A.tail))) := by
  let a := (L.hom A.src A.dst).d A.gr A.arrow
  let B := C.after (.cons a A.tail)
  have hg : C.pre.deg+C.tail.deg+(A.gr-1+A.tail.deg)+r=n := by omega
  have hu : B.pre.deg+B.tail.deg-1+r=n := by
    change C.pre.deg+(C.tail.append (.cons a A.tail)).deg-1+r=n
    rw [deg_append,deg_cons]
    omega
  have W : auditSeamAtCut F B = (auditSeamAtCut F C).append
      (.cons ((right F).push (F.obj A.src) (F.obj A.dst) (A.gr+1) (F.push A.src A.dst (A.gr+1) a))
        ((A.tail.map F).map (right F))) := by rw [audit_prism_cut_append_right_word,map_cons,map_cons]
  unfold auditPrismRightUnaryEvent
  change (if H : C.pre.deg+C.tail.deg+(A.gr-1+A.tail.deg)+r=n then _ else 0) =
    -twist (A.pre.deg+(r-1)) (auditSeamPrismPiece F f n B)
  rw [dif_pos hg]
  simp only [AuditLiteralSlot.withEarlierCut]
  rw [audit_original_prism_unary_right F f C.pre C.tail A.arrow A.tail hg]
  unfold auditSeamPrismPiece
  rw [dif_pos hu]
  have hn : (auditSeamAtCut F B).deg+r=n := by rw [audit_seam_at_cut_weight]; omega
  exact (congrArg (fun x => -twist (C.pre.deg+C.tail.deg+(r-1)) (-twist C.pre.deg x))
      (term_congr f W.symm)).trans
    (congrArg (fun e : ℤ =>
      -twist (e+(r-1)) (-twist C.pre.deg (f (auditSeamAtCut F B) hn))) hC)

theorem audit_prism_unary_relative_row (f : TermsAt (glue F) r)
    (A : AuditLiteralSlot L x z) (h : A.pre.deg+(A.gr-1+A.tail.deg)+r=n) :
    auditAlongInside F (r:=r-1) (fun {_ _ n'} w _ => auditSeamPrism F f w n') A.pre A.arrow A.tail
      (n:=n) (by omega) =
      auditRightBySlot (auditPrismRightUnaryEvent F f n) A +
      auditLeftByNewSlot (auditPrismLeftUnaryEvent F f n) A := by
  let a := (L.hom A.src A.dst).d A.gr A.arrow
  let V := A.pre.append (.cons a (.nil A.src))
  let K := fun q : (M.hom (F.obj x) (F.obj z)).X n => -twist (A.pre.deg+(r-1)) q
  have kz : K 0=0 := by simp [K,DiagonalEnriched.twist_zero]
  have ka : ∀ a b, K (a+b)=K a+K b := by intro a b; simp only [K,audit_cup_twist_add]; abel
  have TR := audit_literal_cut_fold_transport (audit_literal_cut_trace (.nil z) A.pre)
    (fun C => auditSeamPrismPiece F f n (C.after (.cons a A.tail)))
    (fun C => auditPrismRightUnaryEvent F f n (A.withEarlierCut C)) K kz ka (by
      intro C hC
      have E := audit_literal_cut_trace_weight (.nil z) A.pre C hC
      rw [deg_nil,zero_add] at E
      exact audit_prism_right_unary_event_changed_read F f A C h E)
  have TL := audit_literal_cut_fold_transport (audit_literal_cut_trace (.nil A.src) A.tail)
    (fun C => auditSeamPrismPiece F f n (C.withFixedPrefix V))
    (fun C => auditPrismLeftUnaryEvent F f n (A.withLaterCut C)) K kz ka (by
      intro C hC
      have E := audit_literal_cut_trace_weight (.nil A.src) A.tail C hC
      rw [deg_nil,zero_add] at E
      exact audit_prism_left_unary_event_changed_read F f A C h E)
  unfold auditAlongInside auditAlongSlot auditSeamPrism auditRightBySlot auditLeftByNewSlot
  change K (((audit_literal_cut_trace (.nil z) (A.pre.append (.cons a A.tail))).map
    (auditSeamPrismPiece F f n)).sum) = _
  rw [audit_literal_cut_trace_between_slot_sides,List.map_append,List.sum_append,List.map_map,List.map_map]
  change K (
    ((audit_literal_cut_trace (.nil z) A.pre).map
      (fun C => auditSeamPrismPiece F f n (C.after (.cons a A.tail)))).sum +
    ((audit_literal_cut_trace (.nil A.src) A.tail).map
      (fun C => auditSeamPrismPiece F f n (C.withFixedPrefix V))).sum) = _
  rw [TR,TL]
  exact ka _ _

#print axioms audit_prism_cut_append_right_word
#print axioms audit_prism_cut_prepend_left_word
#print axioms audit_prism_left_unary_event_changed_read
#print axioms audit_prism_right_unary_event_changed_read
#print axioms audit_prism_unary_relative_row
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
