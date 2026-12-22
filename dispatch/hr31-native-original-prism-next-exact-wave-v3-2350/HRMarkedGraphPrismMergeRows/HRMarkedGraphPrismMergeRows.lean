import HigherReconstruction.HRMarkedGraphPrismUnaryRows
import HigherReconstruction.HRMarkedGraphPrismMerge

/-!
# Exact adjacent-merge rows of the original all-cut prism

On either side of an actual pair, retain the corresponding cut
of the word obtained by the actual composition. The cut strictly
between the two original arrows is the explicit zero in the
pure left event row; its separate mixed contribution is accounted
for by the seam adjacent cancellation, not discarded from rhs.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d e : S} {p q r n : ℤ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def auditPrismLeftMergeEvent (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLeftCupEvent L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun d _ => (L.hom d A.afterObj).X A.gr → (M.hom (F.obj x) (F.obj z)).X n)
    (fun _ => 0)
    (fun {i j q} b u _ a =>
      if H : A.before.deg+(A.gr-1+(q-1+u.deg))+A.right.deg+r=n then
        -twist (A.before.deg+(A.gr-1+(q-1+u.deg)))
          (collapse f (A.before.map (left F)) ((left F).push j A.afterObj A.gr a) ((left F).push i j q b)
            (auditSeamAtCut F (⟨A.cutObj,u,A.right⟩ : AuditLiteralCut L x i)) (n:=n)
            (by simp only [deg_map,audit_seam_at_cut_weight]; omega))
      else 0) A.leftTail A.marked

def auditPrismRightMergeEvent (f : TermsAt (glue F) r) (n : ℤ) (A : AuditRightCupEvent L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun d _ => (L.hom d A.afterObj).X A.gr → (M.hom (F.obj x) (F.obj z)).X n)
    (fun _ => 0)
    (fun {i j q} b w _ a =>
      if H : A.left.deg+A.rightPrefix.deg+(A.gr-1+(q-1+w.deg))+r=n then
        -twist A.left.deg
          (collapse f (auditSeamAtCut F (⟨A.cutObj,A.left,A.rightPrefix⟩ : AuditLiteralCut L A.afterObj z))
            ((right F).push (F.obj j) (F.obj A.afterObj) A.gr (F.push j A.afterObj A.gr a))
            ((right F).push (F.obj i) (F.obj j) q (F.push i j q b))
            ((w.map F).map (right F)) (n:=n) (by simp only [audit_seam_at_cut_weight,deg_map]; omega))
      else 0) A.rightTail A.marked

theorem audit_prism_left_merge_empty (f : TermsAt (glue F) r) (v : Walk L y z)
    (a : (L.hom d y).X p) (w : Walk L x d) :
    auditPrismLeftMergeEvent F f n (⟨d,y,d,p,v,a,.nil d,w⟩ : AuditLeftCupEvent L x z)=0 := rfl

theorem audit_prism_right_merge_empty (f : TermsAt (glue F) r) (v : Walk L d z)
    (u : Walk L y d) (a : (L.hom x y).X p) :
    auditPrismRightMergeEvent F f n (⟨d,x,y,p,v,u,a,.nil x⟩ : AuditRightCupEvent L x z)=0 := rfl

def auditPrismRelativeMergeFace (f : TermsAt (glue F) r) (v : Walk L y z) (a : (L.hom d y).X p)
    (w : Walk L x d) : v.deg+(p-1+w.deg)+r=n → (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun d w => (L.hom d y).X p →
      v.deg+(p-1+w.deg)+r=n → (M.hom (F.obj x) (F.obj z)).X n)
    (fun _ _ => 0)
    (fun b w _ a h => auditAlongCollapse F (r:=r-1)
      (fun {_ _ n'} u _ => auditSeamPrism F f u n') v a b w (n:=n)
        (by rw [deg_cons] at h; omega)) w a

private theorem audit_prism_merge_right_changed_read (f : TermsAt (glue F) r)
    (v : Walk L y z) (a : (L.hom d y).X p) (b : (L.hom e d).X q) (w : Walk L x e)
    (C : AuditLiteralCut L y z) (h : v.deg+(p-1+(q-1+w.deg))+r=n)
    (hC : C.pre.deg+C.tail.deg=v.deg) :
    auditPrismRightMergeEvent F f n
      (⟨C.middle,d,y,p,C.pre,C.tail,a,.cons b w⟩ : AuditRightCupEvent L x z) =
      twist (v.deg+(r-1)+(p-1)) (auditSeamPrismPiece F f n (C.after (.cons (L.m rfl a b) w))) := by
  have hc : C.pre.deg+C.tail.deg+(p-1+(q-1+w.deg))+r=n := by omega
  let U := C.after (.cons (L.m rfl a b) w)
  have hU : U.pre.deg+U.tail.deg-1+r=n := by
    change C.pre.deg+(C.tail.append (.cons (L.m (rfl : p+q=p+q) a b) w)).deg-1+r=n
    rw [deg_append,deg_cons]
    omega
  have E : auditSeamAtCut F U =
    (auditSeamAtCut F C).append (.cons
      ((right F).push (F.obj e) (F.obj y) (p+q) (F.push e y (p+q) (L.m rfl a b)))
      ((w.map F).map (right F))) := by rw [audit_prism_cut_append_right_word,map_cons,map_cons]
  unfold auditPrismRightMergeEvent
  change (if H : C.pre.deg+C.tail.deg+(p-1+(q-1+w.deg))+r=n then _ else 0) =
    twist (v.deg+(r-1)+(p-1)) (auditSeamPrismPiece F f n U)
  rw [dif_pos hc,audit_original_prism_merge_right F f C.pre C.tail a b w hc]
  unfold auditSeamPrismPiece
  rw [dif_pos hU]
  have hn : (auditSeamAtCut F U).deg+r=n := by rw [audit_seam_at_cut_weight]; omega
  exact (congrArg (fun x => twist (C.pre.deg+C.tail.deg+(r-1)+(p-1)) (-twist C.pre.deg x))
      (term_congr f E.symm)).trans
    (congrArg (fun z : ℤ =>
      twist (z+(r-1)+(p-1)) (-twist C.pre.deg (f (auditSeamAtCut F U) hn))) hC)

private theorem audit_prism_merge_left_changed_read (f : TermsAt (glue F) r)
    (v : Walk L y z) (a : (L.hom d y).X p) (b : (L.hom e d).X q) (w : Walk L x e)
    (C : AuditLiteralCut L x e) (h : v.deg+(p-1+(q-1+w.deg))+r=n)
    (hC : C.pre.deg+C.tail.deg=w.deg) :
    auditPrismLeftMergeEvent F f n
      (⟨d,y,C.middle,p,v,a,.cons b C.pre,C.tail⟩ : AuditLeftCupEvent L x z) =
      twist (v.deg+(r-1)+(p-1)) (auditSeamPrismPiece F f n
        (C.withFixedPrefix (v.append (.cons (L.m rfl a b) (.nil e))))) := by
  have hc : v.deg+(p-1+(q-1+C.pre.deg))+C.tail.deg+r=n := by omega
  let V := v.append (.cons (L.m (rfl : p+q=p+q) a b) (.nil e))
  let U := C.withFixedPrefix V
  have hd : U.pre.deg=v.deg+(p+q-1+C.pre.deg) := by
    change (V.append C.pre).deg=_
    dsimp only [V]
    rw [deg_append,deg_append,deg_cons,deg_nil]
    omega
  have hu : U.pre.deg+U.tail.deg-1+r=n := by rw [hd]; change _+C.tail.deg-1+r=n; omega
  have E : auditSeamAtCut F U =
      (v.map (left F)).append (.cons ((left F).push e y (p+q) (L.m rfl a b)) (auditSeamAtCut F C)) := by
    rw [audit_prism_cut_prepend_left_word]
    dsimp only [V]
    simp only [map_append,map_cons,map_nil,audit_cup_slot_append_assoc,append_cons,append_nil]
  unfold auditPrismLeftMergeEvent
  change (if H : v.deg+(p-1+(q-1+C.pre.deg))+C.tail.deg+r=n then _ else 0) =
    twist (v.deg+(r-1)+(p-1)) (auditSeamPrismPiece F f n U)
  rw [dif_pos hc,audit_original_prism_merge_left F f v a b C.pre C.tail hc]
  unfold auditSeamPrismPiece
  rw [dif_pos hu,hd]
  exact congrArg (fun x => twist (v.deg+(r-1)+(p-1)) (-twist (v.deg+(p+q-1+C.pre.deg)) x))
    (term_congr f E.symm)

theorem audit_prism_merge_relative_row (f : TermsAt (glue F) r)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r=n) :
    auditPrismRelativeMergeFace F f v a u h =
      auditRightBySlot (auditPrismRightMergeEvent F f n) (⟨d,y,p,v,a,u⟩ : AuditLiteralSlot L x z) +
      auditLeftByNewSlot (auditPrismLeftMergeEvent F f n) (⟨d,y,p,v,a,u⟩ : AuditLiteralSlot L x z) := by
  cases u with
  | nil =>
    let A : AuditLiteralSlot L x z := ⟨x,y,p,v,a,.nil x⟩
    have Z : ∀ l : List (AuditLiteralCut L y z),
        (l.map (fun C => auditPrismRightMergeEvent F f n (A.withEarlierCut C))).sum=0 := by
      intro l
      induction l with
      | nil => rfl
      | cons C l ih =>
        rw [List.map_cons,List.sum_cons,ih,add_zero]
        exact audit_prism_right_merge_empty F f C.pre C.tail a
    change 0 = ((audit_literal_cut_trace (.nil z) v).map
      (fun C => auditPrismRightMergeEvent F f n (A.withEarlierCut C))).sum +
      (auditPrismLeftMergeEvent F f n (⟨x,y,x,p,v,a,.nil x,.nil x⟩ : AuditLeftCupEvent L x z)+0)
    rw [Z,audit_prism_left_merge_empty,zero_add,zero_add]
  | @cons i _ q b w =>
    let A : AuditLiteralSlot L x z := ⟨d,y,p,v,a,.cons b w⟩
    let c := L.m (rfl : p+q=p+q) a b
    let V := v.append (.cons c (.nil i))
    let B := Walk.cons b (.nil i)
    let K := fun x : (M.hom (F.obj x) (F.obj z)).X n => twist (v.deg+(r-1)+(p-1)) x
    have hg : v.deg+(p-1+(q-1+w.deg))+r=n := h
    have kz : K 0=0 := by simp [K,DiagonalEnriched.twist_zero]
    have ka : ∀ x y, K (x+y)=K x+K y := fun _ _ => audit_cup_twist_add _ _ _
    have TR := audit_literal_cut_fold_transport (audit_literal_cut_trace (.nil z) v)
      (fun C => auditSeamPrismPiece F f n (C.after (.cons c w)))
      (fun C => auditPrismRightMergeEvent F f n (A.withEarlierCut C)) K kz ka (by
        intro C hC
        have E := audit_literal_cut_trace_weight (.nil z) v C hC
        rw [deg_nil,zero_add] at E
        exact audit_prism_merge_right_changed_read F f v a b w C hg E)
    have TL := audit_literal_cut_fold_transport (audit_literal_cut_trace (.nil i) w)
      (fun C => auditSeamPrismPiece F f n (C.withFixedPrefix V))
      (fun C => auditPrismLeftMergeEvent F f n
        (⟨d,y,C.middle,p,v,a,.cons b C.pre,C.tail⟩ : AuditLeftCupEvent L x z)) K kz ka (by
        intro C hC
        have E := audit_literal_cut_trace_weight (.nil i) w C hC
        rw [deg_nil,zero_add] at E
        exact audit_prism_merge_left_changed_read F f v a b w C hg E)
    have TV := audit_literal_cut_trace_fixed_prefix B (Walk.nil (L:=L) i) w
    have hB : B.append (Walk.nil (L:=L) i) = B := rfl
    rw [hB] at TV
    change K (auditSeamPrism F f (v.append (.cons c w)) n) =
      ((audit_literal_cut_trace (.nil z) v).map
        (fun C => auditPrismRightMergeEvent F f n (A.withEarlierCut C))).sum +
      (auditPrismLeftMergeEvent F f n (⟨d,y,d,p,v,a,.nil d,.cons b w⟩ : AuditLeftCupEvent L x z) +
        ((audit_literal_cut_trace B w).map (fun C => auditPrismLeftMergeEvent F f n
          (⟨d,y,C.middle,p,v,a,C.pre,C.tail⟩ : AuditLeftCupEvent L x z))).sum)
    rw [audit_prism_left_merge_empty,zero_add,TV,List.map_map]
    change K (auditSeamPrism F f (v.append (.cons c w)) n) =
      ((audit_literal_cut_trace (.nil z) v).map
        (fun C => auditPrismRightMergeEvent F f n (A.withEarlierCut C))).sum +
      ((audit_literal_cut_trace (.nil i) w).map (fun C => auditPrismLeftMergeEvent F f n
        (⟨d,y,C.middle,p,v,a,.cons b C.pre,C.tail⟩ : AuditLeftCupEvent L x z))).sum
    unfold auditSeamPrism
    rw [audit_literal_cut_trace_between_slot_sides,List.map_append,List.sum_append,
      List.map_map,List.map_map,TR,TL]
    exact ka _ _

#print axioms audit_prism_left_merge_empty
#print axioms audit_prism_right_merge_empty
#print axioms audit_prism_merge_relative_row
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
