import HigherReconstruction.HRMarkedGraphPrismSlotTrace
import HigherReconstruction.HRMarkedGraphSeamContext
import HigherReconstruction.HRMarkedGeneralCupLeftInterchange
import HigherReconstruction.HRMarkedGeneralCupCutTraceFixedPrefix

/-!
# Exact mixed merge columns cancel against each other

In a formed seamed word the last original left slot merges with
the seam, and the seam slot merges with the first original right
slot. The left/right collections have respectively one entry
after/before each literal original arrow. They are the precise
adjacent faces on either side of the same crossed arrow.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z : S} {r n : ℤ}
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

def auditPrismLeftCrossEvent (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLeftCupEvent L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun d _ => (L.hom d A.afterObj).X A.gr → (M.hom (F.obj x) (F.obj z)).X n)
    (fun a =>
      if H : A.before.deg+(A.gr-1+A.right.deg)+r=n then
        -twist (A.before.deg+(A.gr-1))
          (collapse f (A.before.map (left F)) ((left F).push A.cutObj A.afterObj A.gr a)
            (seam F A.cutObj).val ((A.right.map F).map (right F)) (n:=n)
            (by simp only [deg_map]; omega))
      else 0)
    (fun _ _ _ _ => 0) A.leftTail A.marked

def auditPrismLeftCrossSlot (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLiteralSlot L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  auditPrismLeftCrossEvent F f n ⟨A.src,A.dst,A.src,A.gr,A.pre,A.arrow,.nil A.src,A.tail⟩

def auditPrismRightCrossCut (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  -twist C.pre.deg (auditLiteralSlotValue .merge f n (auditPrismSeamGraphSlot F C))

def auditPrismRightCrossSlot (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLiteralSlot L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  auditPrismRightCrossCut F f n ⟨A.dst,A.pre,.cons A.arrow A.tail⟩

private theorem auditPrismCrossMapZero {E G : Type*} [AddMonoid G]
    (xs : List E) (h : E → G) (ez : ∀ a ∈ xs, h a=0) : (xs.map h).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ez a (List.mem_cons_self ..),
      ih (fun b hb => ez b (List.mem_cons_of_mem _ hb)),zero_add]

private theorem audit_prism_left_cross_row_cons {i j : S} {p q : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L y z) (a : (L.hom j y).X p)
    (b : (L.hom i j).X q) (w : Walk L x i) :
    auditLeftByNewSlot (auditPrismLeftCrossEvent F f n)
        (⟨j,y,p,v,a,.cons b w⟩ : AuditLiteralSlot L x z) =
      auditPrismLeftCrossSlot F f n (⟨j,y,p,v,a,.cons b w⟩ : AuditLiteralSlot L x z) := by
  let U := Walk.cons (y:=i) (z:=j) b (.nil i)
  let A : AuditLiteralSlot L x z := ⟨j,y,p,v,a,.cons b w⟩
  have E := audit_literal_cut_trace_fixed_prefix U (Walk.nil (L:=L) i) w
  have hU : U.append (Walk.nil (L:=L) i) = U := rfl
  rw [hU] at E
  change auditPrismLeftCrossSlot F f n A +
      ((audit_literal_cut_trace U w).map (fun C => auditPrismLeftCrossEvent F f n (A.withLaterCut C))).sum =
    auditPrismLeftCrossSlot F f n A
  rw [E,List.map_map]
  have H : ((audit_literal_cut_trace (.nil i) w).map (fun C =>
      auditPrismLeftCrossEvent F f n (A.withLaterCut (C.withFixedPrefix U)))).sum=0 := by
    apply auditPrismCrossMapZero
    intro C _
    rfl
  change _ +
    ((audit_literal_cut_trace (.nil i) w).map (fun C =>
      auditPrismLeftCrossEvent F f n (A.withLaterCut (C.withFixedPrefix U)))).sum = _
  rw [H,add_zero]


theorem audit_prism_left_cross_row (f : TermsAt (glue F) r) (A : AuditLiteralSlot L x z) :
    auditLeftByNewSlot (auditPrismLeftCrossEvent F f n) A = auditPrismLeftCrossSlot F f n A := by
  rcases A with ⟨d,y,p,v,a,w⟩
  cases w with
  | nil =>
    change auditPrismLeftCrossSlot F f n (⟨x,y,p,v,a,.nil x⟩ : AuditLiteralSlot L x z)+0=_
    rw [add_zero]
  | cons b w => exact audit_prism_left_cross_row_cons F f v a b w

private theorem audit_prism_right_cross_cut_empty (f : TermsAt (glue F) r) (v : Walk L x z) :
    auditPrismRightCrossCut F f n (⟨x,v,.nil x⟩ : AuditLiteralCut L x z)=0 := by
  unfold auditPrismRightCrossCut auditLiteralSlotValue
  have E : (auditPrismSeamGraphSlot F (⟨x,v,.nil x⟩ : AuditLiteralCut L x z)).pre.deg+
    ((auditPrismSeamGraphSlot F (⟨x,v,.nil x⟩ : AuditLiteralCut L x z)).gr-1+
      (auditPrismSeamGraphSlot F (⟨x,v,.nil x⟩ : AuditLiteralCut L x z)).tail.deg)+r+1=n →
    (0 : (M.hom (F.obj x) (F.obj z)).X n)=0 := by intro _; rfl
  simp only [auditFaceAt]
  split
  · change -twist v.deg (0 : (M.hom (F.obj x) (F.obj z)).X n)=0
    rw [DiagonalEnriched.twist_zero,neg_zero]
  · rw [DiagonalEnriched.twist_zero,neg_zero]

theorem audit_prism_right_cross_cut_fold (f : TermsAt (glue F) r)
    (v : Walk L y z) (w : Walk L x y) :
    ((audit_literal_cut_trace v w).map (auditPrismRightCrossCut F f n)).sum =
      ((audit_literal_slot_trace v w).map (auditPrismRightCrossSlot F f n)).sum := by
  induction w with
  | nil =>
    change auditPrismRightCrossCut F f n (⟨x,v,.nil x⟩ : AuditLiteralCut L x z)+0=0
    rw [add_zero,audit_prism_right_cross_cut_empty]
  | @cons i j p a w ih =>
    let V := v.append (.cons a (.nil i))
    change auditPrismRightCrossSlot F f n (⟨i,j,p,v,a,w⟩ : AuditLiteralSlot L x z) +
        ((audit_literal_cut_trace V w).map (auditPrismRightCrossCut F f n)).sum =
      auditPrismRightCrossSlot F f n (⟨i,j,p,v,a,w⟩ : AuditLiteralSlot L x z) +
        ((audit_literal_slot_trace V w).map (auditPrismRightCrossSlot F f n)).sum
    rw [ih V]

theorem audit_prism_cross_slot_cancel (f : TermsAt (glue F) r) (A : AuditLiteralSlot L x z) :
    auditPrismLeftCrossSlot F f n A+auditPrismRightCrossSlot F f n A=0 := by
  let C : AuditLiteralCut L x z := ⟨A.dst,A.pre,.cons A.arrow A.tail⟩
  have E : (auditPrismSeamGraphSlot F C).pre.deg+
      ((auditPrismSeamGraphSlot F C).gr-1+(auditPrismSeamGraphSlot F C).tail.deg)+r+1=n ↔
        A.pre.deg+(A.gr-1+A.tail.deg)+r=n := by
    simp only [C,auditPrismSeamGraphSlot,deg_map,deg_cons]
    omega
  dsimp only [auditPrismLeftCrossSlot,auditPrismLeftCrossEvent,auditPrismRightCrossSlot,
    auditPrismRightCrossCut,auditLiteralSlotValue]
  by_cases H : A.pre.deg+(A.gr-1+A.tail.deg)+r=n
  · rw [dif_pos H,dif_pos (E.mpr H)]
    have h : (A.pre.map (left F)).deg+(A.gr-1+(0-1+((A.tail.map F).map (right F)).deg))+r+1=n := by
      simp only [deg_map]
      omega
    have Q := audit_graph_seam_adjacent_face_cancels F f (A.pre.map (left F)) A.arrow
      ((A.tail.map F).map (right F)) h
    simpa only [deg_map] using Q
  · rw [dif_neg H,dif_neg (fun e => H (E.mp e)),DiagonalEnriched.twist_zero,neg_zero,zero_add]

private theorem auditPrismCrossSumAdd {E G : Type*} [AddCommMonoid G] (xs : List E) (f g : E → G) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem audit_prism_mixed_merge_columns_cancel (f : TermsAt (glue F) r) (w : Walk L x z) :
    ((audit_literal_cut_trace (.nil z) w).map
        (auditLeftByCut (auditPrismLeftCrossEvent F f n))).sum +
      ((audit_literal_cut_trace (.nil z) w).map (auditPrismRightCrossCut F f n)).sum=0 := by
  have H := audit_left_cup_sum_interchange (auditPrismLeftCrossEvent F f n) (.nil z) w
  change _ = 0+_ at H
  rw [zero_add] at H
  rw [H,audit_prism_right_cross_cut_fold,← auditPrismCrossSumAdd]
  apply auditPrismCrossMapZero
  intro A _
  rw [audit_prism_left_cross_row,audit_prism_cross_slot_cancel]

#print axioms audit_prism_left_cross_row
#print axioms audit_prism_right_cross_cut_fold
#print axioms audit_prism_cross_slot_cancel
#print axioms audit_prism_mixed_merge_columns_cancel
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
