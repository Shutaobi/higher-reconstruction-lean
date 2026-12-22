import HigherReconstruction.HRMarkedPrismSlotWeight31
import HigherReconstruction.HRMarkedGraphPrismMergeRows
import HigherReconstruction.HRMarkedGraphPrismMixedMerge

/-!
# Exact merged columns of the original seamed word

The formed graph slot trace is used verbatim. An original left
slot either merges with the next left arrow or with the seam, and
a right slot merges only with the next right arrow. The separate
seam slot supplies the other mixed column. Their already paired
finite sums cancel, leaving the true relative adjacent merges.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z : S} {r n : ℤ}
set_option maxHeartbeats 5500000
set_option maxRecDepth 8600

def auditPrismMergeCut (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : C.pre.deg+C.tail.deg+r=n then
    -twist C.pre.deg (auditFaceScan (k:=k) (L:=glue F) .merge f (.nil (.inl z))
      (auditSeamAtCut F C) (n:=n) (by rw [deg_nil,zero_add,audit_seam_at_cut_weight]; omega))
  else 0

private theorem auditPrismCollapsePrefixCongr (f : TermsAt (glue F) r)
    {i j d e z : S ⊕ T} {p q : ℤ} (a : ((glue F).hom d j).X p)
    (b : ((glue F).hom e d).X q) (w : Walk (glue F) i e) {v v' : Walk (glue F) j z}
    {h : v.deg+(p-1+(q-1+w.deg))+r+1=n} {h' : v'.deg+(p-1+(q-1+w.deg))+r+1=n}
    (E : v=v') : collapse f v a b w h = collapse f v' a b w h' := by
  subst v'
  rfl

theorem audit_prism_merge_left_graph_slot (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (A : AuditLiteralSlot L C.middle z)
    (hC : C.pre.deg+C.tail.deg+r=n) (hA : A.pre.deg+(A.gr-1+A.tail.deg)=C.pre.deg) :
    -twist C.pre.deg (auditLiteralSlotValue .merge f n (auditPrismLeftGraphSlot F C A)) =
      auditPrismLeftMergeEvent F f n (A.withRight C.tail) +
        auditPrismLeftCrossEvent F f n (A.withRight C.tail) := by
  have hg : (auditPrismLeftGraphSlot F C A).pre.deg+
      ((auditPrismLeftGraphSlot F C A).gr-1+(auditPrismLeftGraphSlot F C A).tail.deg)+r+1=n := by
    simp only [auditPrismLeftGraphSlot,AuditLiteralSlot.after,AuditLiteralSlot.mapLeg,
      auditPrismSeamTail,deg_append,deg_map,deg_cons]
    omega
  rcases A with ⟨d,y,p,v,a,u⟩
  change v.deg+(p-1+u.deg)=C.pre.deg at hA
  unfold auditLiteralSlotValue
  rw [dif_pos hg]
  cases u with
  | nil =>
    have hr : v.deg+(p-1+C.tail.deg)+r=n := by rw [deg_nil] at hA; omega
    unfold auditPrismLeftMergeEvent auditPrismLeftCrossEvent
    change _ = 0 + (if H : v.deg+(p-1+C.tail.deg)+r=n then _ else 0)
    rw [dif_pos hr,zero_add,← hA,deg_nil,add_zero]
    rfl
  | @cons i _ q b u =>
    have hr : v.deg+(p-1+(q-1+u.deg))+C.tail.deg+r=n := by rw [deg_cons] at hA; omega
    unfold auditPrismLeftMergeEvent auditPrismLeftCrossEvent
    change _ = (if H : v.deg+(p-1+(q-1+u.deg))+C.tail.deg+r=n then _ else 0) + 0
    rw [dif_pos hr,add_zero,← hA,deg_cons]
    rfl

theorem audit_prism_merge_right_graph_slot (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (A : AuditLiteralSlot L x C.middle)
    (hC : C.pre.deg+C.tail.deg+r=n) (hA : A.pre.deg+(A.gr-1+A.tail.deg)=C.tail.deg) :
    -twist C.pre.deg (auditLiteralSlotValue .merge f n (auditPrismRightGraphSlot F C A)) =
      auditPrismRightMergeEvent F f n (A.withLeft C.pre) := by
  let B := auditPrismRightGraphSlot F C A
  let V := auditSeamAtCut F (⟨C.middle,C.pre,A.pre⟩ : AuditLiteralCut L A.dst z)
  have E : B.pre=V := by
    simp only [V,B,auditSeamAtCut,auditPrismRightGraphSlot,AuditLiteralSlot.mapLeg,
      AuditLiteralSlot.withLiteralPrefix,auditPrismSeamPrefix,audit_cup_slot_append_assoc,append_cons]
    rfl
  have hg : B.pre.deg+(B.gr-1+B.tail.deg)+r+1=n := by
    rw [E]
    simp only [V,audit_seam_at_cut_weight,B,auditPrismRightGraphSlot,AuditLiteralSlot.mapLeg,
      AuditLiteralSlot.withLiteralPrefix,deg_map]
    omega
  change -twist C.pre.deg (auditLiteralSlotValue .merge f n B)=_
  unfold auditLiteralSlotValue
  rw [dif_pos hg]
  rcases A with ⟨d,y,p,v,a,w⟩
  change v.deg+(p-1+w.deg)=C.tail.deg at hA
  cases w with
  | nil =>
    change -twist C.pre.deg (0 : (M.hom (F.obj x) (F.obj z)).X n)=0
    rw [DiagonalEnriched.twist_zero,neg_zero]
  | @cons i _ q b w =>
    have hr : C.pre.deg+v.deg+(p-1+(q-1+w.deg))+r=n := by rw [deg_cons] at hA; omega
    unfold auditPrismRightMergeEvent
    change _ = (if H : C.pre.deg+v.deg+(p-1+(q-1+w.deg))+r=n then _ else 0)
    rw [dif_pos hr]
    let gb := (right F).push (F.obj i) (F.obj d) q (F.push i d q b)
    let gw := (w.map F).map (right F)
    have hb : B.pre.deg+(p-1+(q-1+gw.deg))+r+1=n := by
      have hh := hg
      change B.pre.deg+(p-1+(Walk.cons gb gw).deg)+r+1=n at hh
      rw [deg_cons] at hh
      exact hh
    have hv : V.deg+(p-1+(q-1+gw.deg))+r+1=n := by rw [← E]; exact hb
    change -twist C.pre.deg (collapse f B.pre B.arrow gb gw hb) =
      -twist C.pre.deg (collapse f V B.arrow gb gw hv)
    exact congrArg (fun x => -twist C.pre.deg x)
      (auditPrismCollapsePrefixCongr F f B.arrow gb gw (h:=hb) (h':=hv) E)

private theorem auditPrismMergeSumPointAdd {A G : Type*} [AddCommMonoid G] (xs : List A) (f g : A → G) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem audit_prism_merge_exact_cut_column (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (hC : C.pre.deg+C.tail.deg+r=n) :
    auditPrismMergeCut F f n C =
      (auditLeftByCut (auditPrismLeftMergeEvent F f n) C +
        auditRightByCut (auditPrismRightMergeEvent F f n) C) +
      (auditLeftByCut (auditPrismLeftCrossEvent F f n) C + auditPrismRightCrossCut F f n C) := by
  let D := fun a : (M.hom (F.obj x) (F.obj z)).X n => -twist C.pre.deg a
  have hz : D 0=0 := by simp [D,DiagonalEnriched.twist_zero]
  have ha : ∀ a b, D (a+b)=D a+D b := by intro a b; simp only [D,audit_cup_twist_add]; abel
  have EL := audit_literal_cut_fold_transport (audit_literal_slot_trace (.nil z) C.pre)
    (fun A => auditLiteralSlotValue .merge f n (auditPrismLeftGraphSlot F C A))
    (fun A => auditPrismLeftMergeEvent F f n (A.withRight C.tail) +
      auditPrismLeftCrossEvent F f n (A.withRight C.tail)) D hz ha (by
      intro A hA
      have E := audit_prism_literal_slot_weight31 (.nil z) C.pre A hA
      rw [deg_nil,zero_add] at E
      exact (audit_prism_merge_left_graph_slot F f C A hC E).symm)
  have ER := audit_literal_cut_fold_transport (audit_literal_slot_trace (.nil C.middle) C.tail)
    (fun A => auditLiteralSlotValue .merge f n (auditPrismRightGraphSlot F C A))
    (fun A => auditPrismRightMergeEvent F f n (A.withLeft C.pre)) D hz ha (by
      intro A hA
      have E := audit_prism_literal_slot_weight31 (.nil C.middle) C.tail A hA
      rw [deg_nil,zero_add] at E
      exact (audit_prism_merge_right_graph_slot F f C A hC E).symm)
  unfold auditPrismMergeCut
  rw [dif_pos hC,audit_face_scan_eq_literal_trace,audit_prism_original_slot_trace,
    List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_map,List.map_map]
  change D (
    ((audit_literal_slot_trace (.nil z) C.pre).map
      (fun A => auditLiteralSlotValue .merge f n (auditPrismLeftGraphSlot F C A))).sum +
    (auditLiteralSlotValue .merge f n (auditPrismSeamGraphSlot F C) +
      ((audit_literal_slot_trace (.nil C.middle) C.tail).map
        (fun A => auditLiteralSlotValue .merge f n (auditPrismRightGraphSlot F C A))).sum)) = _
  rw [ha,ha,← EL,← ER,auditPrismMergeSumPointAdd]
  change auditLeftByCut (auditPrismLeftMergeEvent F f n) C +
      auditLeftByCut (auditPrismLeftCrossEvent F f n) C +
      (auditPrismRightCrossCut F f n C + auditRightByCut (auditPrismRightMergeEvent F f n) C) = _
  abel

def auditPrismMergeRelativeSlot (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLiteralSlot L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : A.pre.deg+(A.gr-1+A.tail.deg)+r=n then
    auditPrismRelativeMergeFace F f A.pre A.arrow A.tail H
  else 0

theorem audit_prism_merge_total (f : TermsAt (glue F) r) (w : Walk L x z) (h : w.deg+r=n) :
    ((audit_literal_cut_trace (.nil z) w).map (auditPrismMergeCut F f n)).sum =
      ((audit_literal_slot_trace (.nil z) w).map (auditPrismMergeRelativeSlot F f n)).sum := by
  let KL : AuditLeftCupEvent L x z → (M.hom (F.obj x) (F.obj z)).X n :=
    auditPrismLeftMergeEvent F f n
  let KR : AuditRightCupEvent L x z → (M.hom (F.obj x) (F.obj z)).X n :=
    auditPrismRightMergeEvent F f n
  let KX : AuditLeftCupEvent L x z → (M.hom (F.obj x) (F.obj z)).X n :=
    auditPrismLeftCrossEvent F f n
  let KY : AuditLiteralCut L x z → (M.hom (F.obj x) (F.obj z)).X n :=
    auditPrismRightCrossCut F f n
  have H := audit_walk_cup_input_event_join w (auditPrismMergeRelativeSlot F f n) KL KR (by
    intro A hA
    have E := audit_prism_literal_slot_weight31 (.nil z) w A hA
    rw [deg_nil,zero_add] at E
    have e : A.pre.deg+(A.gr-1+A.tail.deg)+r=n := by rw [E,h]
    unfold auditPrismMergeRelativeSlot
    rw [dif_pos e]
    exact audit_prism_merge_relative_row F f A.pre A.arrow A.tail e)
  have Hsum : ((audit_literal_cut_trace (.nil z) w).map (auditPrismMergeCut F f n)).sum =
      ((audit_literal_cut_trace (.nil z) w).map
        (fun C => (auditLeftByCut KL C+auditRightByCut KR C)+(auditLeftByCut KX C+KY C))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro C hC
    have E := audit_literal_cut_trace_weight (.nil z) w C hC
    rw [deg_nil,zero_add] at E
    exact audit_prism_merge_exact_cut_column F f C (by rw [E,h])
  rw [Hsum,auditPrismMergeSumPointAdd,auditPrismMergeSumPointAdd,
    auditPrismMergeSumPointAdd,H]
  have Hcross : ((audit_literal_cut_trace (.nil z) w).map (auditLeftByCut KX)).sum+
      ((audit_literal_cut_trace (.nil z) w).map KY).sum=0 :=
    audit_prism_mixed_merge_columns_cancel F f w
  rw [Hcross,add_zero]

#print axioms audit_prism_merge_left_graph_slot
#print axioms audit_prism_merge_right_graph_slot
#print axioms audit_prism_merge_exact_cut_column
#print axioms audit_prism_merge_total
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
