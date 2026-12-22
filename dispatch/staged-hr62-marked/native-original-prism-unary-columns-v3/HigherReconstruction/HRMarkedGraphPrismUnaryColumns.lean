import HigherReconstruction.HRMarkedPrismSlotWeight31
import HigherReconstruction.HRMarkedGraphPrismUnaryRows
import HigherReconstruction.HRMarkedGraphPrismSlotTrace
import HigherReconstruction.HRMarkedGraphSeamContext

/-!
# Exact unary columns on the fully formed original graph words

The signed graph scan is partitioned by its exact formed slot
trace: original left slots, the actual closed seam (zero), and
original right slots. The pure entries are those same coefficients
as the updated-word rows; the checked ordered event interchange
therefore joins the *entire* unary column at all original cuts.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z : S} {r n : ℤ}
set_option maxHeartbeats 4900000
set_option maxRecDepth 8300

def auditPrismUnaryCut (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : C.pre.deg+C.tail.deg+r=n then
    -twist C.pre.deg (auditFaceScan (k:=k) (L:=glue F) .unary f (.nil (.inl z))
      (auditSeamAtCut F C) (n:=n) (by rw [deg_nil,zero_add,audit_seam_at_cut_weight]; omega))
  else 0

private theorem auditPrismInsidePrefixCongr (f : TermsAt (glue F) r)
    {i j d z : S ⊕ T} {p : ℤ} (a : ((glue F).hom d j).X p)
    (w : Walk (glue F) i d) {v v' : Walk (glue F) j z}
    {h : v.deg+(p-1+w.deg)+r+1=n} {h' : v'.deg+(p-1+w.deg)+r+1=n} (E : v=v') :
    inside f v a w h = inside f v' a w h' := by
  subst v'
  rfl

theorem audit_prism_unary_left_graph_slot (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (A : AuditLiteralSlot L C.middle z)
    (hC : C.pre.deg+C.tail.deg+r=n) (hA : A.pre.deg+(A.gr-1+A.tail.deg)=C.pre.deg) :
    auditPrismLeftUnaryEvent F f n (A.withRight C.tail) =
      -twist C.pre.deg (auditLiteralSlotValue .unary f n (auditPrismLeftGraphSlot F C A)) := by
  have ht : A.pre.deg+(A.gr-1+A.tail.deg+C.tail.deg)+r=n := by omega
  have hg : (auditPrismLeftGraphSlot F C A).pre.deg+
      ((auditPrismLeftGraphSlot F C A).gr-1+(auditPrismLeftGraphSlot F C A).tail.deg)+r+1=n := by
    simp only [auditPrismLeftGraphSlot,AuditLiteralSlot.after,AuditLiteralSlot.mapLeg,
      auditPrismSeamTail,deg_append,deg_map,deg_cons]
    omega
  unfold auditPrismLeftUnaryEvent auditLiteralSlotValue
  change (if H : A.pre.deg+(A.gr-1+A.tail.deg+C.tail.deg)+r=n then _ else 0) = _
  rw [dif_pos ht,dif_pos hg,← hA]
  rfl

theorem audit_prism_unary_right_graph_slot (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (A : AuditLiteralSlot L x C.middle)
    (hC : C.pre.deg+C.tail.deg+r=n) (hA : A.pre.deg+(A.gr-1+A.tail.deg)=C.tail.deg) :
    auditPrismRightUnaryEvent F f n (A.withLeft C.pre) =
      -twist C.pre.deg (auditLiteralSlotValue .unary f n (auditPrismRightGraphSlot F C A)) := by
  let B := auditPrismRightGraphSlot F C A
  let V := auditSeamAtCut F (⟨C.middle,C.pre,A.pre⟩ : AuditLiteralCut L A.dst z)
  have E : V=B.pre := by
    simp only [V,B,auditSeamAtCut,auditPrismRightGraphSlot,AuditLiteralSlot.mapLeg,
      AuditLiteralSlot.withLiteralPrefix,auditPrismSeamPrefix,audit_cup_slot_append_assoc,append_cons]
    rfl
  have hg : B.pre.deg+(B.gr-1+B.tail.deg)+r+1=n := by
    rw [← E]
    simp only [V,audit_seam_at_cut_weight,B,auditPrismRightGraphSlot,AuditLiteralSlot.mapLeg,
      AuditLiteralSlot.withLiteralPrefix,deg_map]
    omega
  have ht : C.pre.deg+A.pre.deg+(A.gr-1+A.tail.deg)+r=n := by omega
  unfold auditPrismRightUnaryEvent auditLiteralSlotValue
  change (if H : C.pre.deg+A.pre.deg+(A.gr-1+A.tail.deg)+r=n then _ else 0) =
    -twist C.pre.deg (if H : B.pre.deg+(B.gr-1+B.tail.deg)+r+1=n then _ else 0)
  rw [dif_pos ht,dif_pos hg]
  have hv : V.deg+(B.gr-1+B.tail.deg)+r+1=n := by rw [E]; exact hg
  change -twist C.pre.deg (inside f V B.arrow B.tail hv) =
    -twist C.pre.deg (inside f B.pre B.arrow B.tail hg)
  exact congrArg (fun x => -twist C.pre.deg x)
    (auditPrismInsidePrefixCongr F f B.arrow B.tail (h:=hv) (h':=hg) E)

theorem audit_prism_unary_middle_graph_slot (f : TermsAt (glue F) r) (hf : Multilinear f)
    (C : AuditLiteralCut L x z) (hC : C.pre.deg+C.tail.deg+r=n) :
    auditLiteralSlotValue .unary f n (auditPrismSeamGraphSlot F C)=0 := by
  have hg : (auditPrismSeamGraphSlot F C).pre.deg+
      ((auditPrismSeamGraphSlot F C).gr-1+(auditPrismSeamGraphSlot F C).tail.deg)+r+1=n := by
    simp only [auditPrismSeamGraphSlot,deg_map]
    omega
  unfold auditLiteralSlotValue
  rw [dif_pos hg]
  exact audit_graph_seam_unary_face_zero F f hf (C.pre.map (left F)) ((C.tail.map F).map (right F)) hg

theorem audit_prism_unary_exact_cut_column (f : TermsAt (glue F) r) (hf : Multilinear f)
    (C : AuditLiteralCut L x z) (hC : C.pre.deg+C.tail.deg+r=n) :
    auditPrismUnaryCut F f n C =
      auditLeftByCut (auditPrismLeftUnaryEvent F f n) C +
      auditRightByCut (auditPrismRightUnaryEvent F f n) C := by
  let D := fun a : (M.hom (F.obj x) (F.obj z)).X n => -twist C.pre.deg a
  have hz : D 0=0 := by simp [D,DiagonalEnriched.twist_zero]
  have ha : ∀ a b, D (a+b)=D a+D b := by intro a b; simp only [D,audit_cup_twist_add]; abel
  have EL := audit_literal_cut_fold_transport (audit_literal_slot_trace (.nil z) C.pre)
    (fun A => auditLiteralSlotValue .unary f n (auditPrismLeftGraphSlot F C A))
    (fun A => auditPrismLeftUnaryEvent F f n (A.withRight C.tail)) D hz ha (by
      intro A hA
      have E := audit_prism_literal_slot_weight31 (.nil z) C.pre A hA
      rw [deg_nil,zero_add] at E
      exact audit_prism_unary_left_graph_slot F f C A hC E)
  have ER := audit_literal_cut_fold_transport (audit_literal_slot_trace (.nil C.middle) C.tail)
    (fun A => auditLiteralSlotValue .unary f n (auditPrismRightGraphSlot F C A))
    (fun A => auditPrismRightUnaryEvent F f n (A.withLeft C.pre)) D hz ha (by
      intro A hA
      have E := audit_prism_literal_slot_weight31 (.nil C.middle) C.tail A hA
      rw [deg_nil,zero_add] at E
      exact audit_prism_unary_right_graph_slot F f C A hC E)
  unfold auditPrismUnaryCut
  rw [dif_pos hC,audit_face_scan_eq_literal_trace,audit_prism_original_slot_trace,
    List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_map,List.map_map,
    audit_prism_unary_middle_graph_slot F f hf C hC,zero_add]
  change D (
    ((audit_literal_slot_trace (.nil z) C.pre).map
      (fun A => auditLiteralSlotValue .unary f n (auditPrismLeftGraphSlot F C A))).sum +
    ((audit_literal_slot_trace (.nil C.middle) C.tail).map
      (fun A => auditLiteralSlotValue .unary f n (auditPrismRightGraphSlot F C A))).sum) = _
  rw [ha,← EL,← ER]
  all_goals rfl

def auditPrismUnaryRelativeSlot (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLiteralSlot L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : A.pre.deg+(A.gr-1+A.tail.deg)+r=n then
    auditAlongInside F (r:=r-1) (fun {_ _ n'} w _ => auditSeamPrism F f w n') A.pre A.arrow A.tail
      (n:=n) (by omega)
  else 0

private theorem auditPrismSumPointAdd {A G : Type*} [AddCommMonoid G] (xs : List A) (f g : A → G) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem audit_prism_unary_total (f : TermsAt (glue F) r) (hf : Multilinear f)
    (w : Walk L x z) (h : w.deg+r=n) :
    ((audit_literal_cut_trace (.nil z) w).map (auditPrismUnaryCut F f n)).sum =
      ((audit_literal_slot_trace (.nil z) w).map (auditPrismUnaryRelativeSlot F f n)).sum := by
  let KL : AuditLeftCupEvent L x z → (M.hom (F.obj x) (F.obj z)).X n :=
    auditPrismLeftUnaryEvent F f n
  let KR : AuditRightCupEvent L x z → (M.hom (F.obj x) (F.obj z)).X n :=
    auditPrismRightUnaryEvent F f n
  have H := audit_walk_cup_input_event_join w (auditPrismUnaryRelativeSlot F f n) KL KR (by
    intro A hA
    have E := audit_prism_literal_slot_weight31 (.nil z) w A hA
    rw [deg_nil,zero_add] at E
    have e : A.pre.deg+(A.gr-1+A.tail.deg)+r=n := by rw [E,h]
    unfold auditPrismUnaryRelativeSlot
    rw [dif_pos e]
    exact audit_prism_unary_relative_row F f A e)
  rw [H,← auditPrismSumPointAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro C hC
  have E := audit_literal_cut_trace_weight (.nil z) w C hC
  rw [deg_nil,zero_add] at E
  exact audit_prism_unary_exact_cut_column F f hf C (by rw [E,h])

#print axioms audit_prism_unary_left_graph_slot
#print axioms audit_prism_unary_right_graph_slot
#print axioms audit_prism_unary_middle_graph_slot
#print axioms audit_prism_unary_exact_cut_column
#print axioms audit_prism_unary_total
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
