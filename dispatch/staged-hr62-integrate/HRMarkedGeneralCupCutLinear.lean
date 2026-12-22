import HigherReconstruction.HRMarkedGeneralCupTraceValues
import HigherReconstruction.HRMarkedGeneralCupOutputPiece

/-!
# Pointwise additive factors of the original signed cup cut

Apply the original cut to one whole original face scan. These exact
two coefficient functions commute with a finite list sum, so a later
cut-first column need only identify each literal marked summand.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r s n : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6750

def auditCupInputFace (kind : AuditInputFace) (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {_ y n'} w h => auditFaceScan (k:=k) (L:=L) kind f (.nil y) w (n:=n')
    (by rw [deg_nil,zero_add]; omega)

def auditLeftCutApply (g : TermsAt L s) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+1+s)=n)
    (a : (L.hom C.middle z).X (C.pre.deg+r+1)) : (L.hom x z).X n :=
  twist (s*C.pre.deg)
    (L.m (show (C.pre.deg+r+1)+(C.tail.deg+s)=n by omega) a (g C.tail rfl))

def auditRightCutApply (f : TermsAt L r) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+(s+1))=n)
    (b : (L.hom x C.middle).X (C.tail.deg+s+1)) : (L.hom x z).X n :=
  twist r (twist ((s+1)*C.pre.deg)
    (L.m (show (C.pre.deg+r)+(C.tail.deg+s+1)=n by omega) (f C.pre rfl) b))

theorem audit_left_cut_apply_zero (g : TermsAt L s) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+1+s)=n) :
    auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h 0 = 0 := by
  unfold auditLeftCutApply
  rw [map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero]

theorem audit_left_cut_apply_add (g : TermsAt L s) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+1+s)=n)
    (a b : (L.hom C.middle z).X (C.pre.deg+r+1)) :
    auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h (a+b) =
      auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h a +
        auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h b := by
  unfold auditLeftCutApply
  rw [map_add,LinearMap.add_apply]
  exact audit_cup_twist_add _ _ _

theorem audit_right_cut_apply_zero (f : TermsAt L r) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+(s+1))=n) :
    auditRightCutApply (k:=k) (L:=L) (s:=s) f C h 0 = 0 := by
  unfold auditRightCutApply
  rw [map_zero,DiagonalEnriched.twist_zero,DiagonalEnriched.twist_zero]

theorem audit_right_cut_apply_add (f : TermsAt L r) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+(s+1))=n)
    (a b : (L.hom x C.middle).X (C.tail.deg+s+1)) :
    auditRightCutApply (k:=k) (L:=L) (s:=s) f C h (a+b) =
      auditRightCutApply (k:=k) (L:=L) (s:=s) f C h a +
        auditRightCutApply (k:=k) (L:=L) (s:=s) f C h b := by
  unfold auditRightCutApply
  rw [map_add]
  rw [audit_cup_twist_add,audit_cup_twist_add]

theorem audit_literal_cut_fold_transport {E A B : Type*} [AddMonoid A] [AddMonoid B]
    (xs : List E) (F : E → A) (G : E → B) (H : A → B)
    (hz : H 0=0) (ha : ∀ a b, H (a+b)=H a+H b)
    (pt : ∀ e ∈ xs, G e=H (F e)) :
    (xs.map G).sum = H ((xs.map F).sum) := by
  induction xs with
  | nil => exact hz.symm
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ha,pt e (List.mem_cons_self ..),ih (fun b hb => pt b (List.mem_cons_of_mem _ hb))]

private theorem cutLinearPieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ha : v.deg+r=i) (hb : w.deg+s=j) (hc : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m hc (f v ha) (g w hb)) := by
  subst i
  subst j
  rfl

theorem audit_left_cut_face_factor (kind : AuditInputFace)
    (f : TermsAt L r) (g : TermsAt L s) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+1+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace kind f) g C.pre C.tail h =
      auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h
        (((audit_literal_slot_trace (.nil z) C.pre).map
          (auditLiteralSlotValue kind f (C.pre.deg+r+1))).sum) := by
  have ha : C.pre.deg+(r+1)=C.pre.deg+r+1 := by omega
  have hc : (C.pre.deg+r+1)+(C.tail.deg+s)=n := by omega
  have hs : (Walk.nil (L:=L) z).deg+C.pre.deg+r+1=C.pre.deg+r+1 := by rw [deg_nil,zero_add]
  rw [cutLinearPieceAt (k:=k) (L:=L) (r:=r+1) (s:=s)
      (auditCupInputFace kind f) g C.pre C.tail ha rfl hc h,
    ← audit_face_scan_eq_literal_trace (k:=k) (L:=L) kind f (.nil z) C.pre hs] <;> rfl

theorem audit_right_cut_face_factor (kind : AuditInputFace)
    (f : TermsAt L r) (g : TermsAt L s) (C : AuditLiteralCut L x z)
    (h : C.pre.deg+C.tail.deg+(r+(s+1))=n) :
    twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace kind g) C.pre C.tail h) =
      auditRightCutApply (k:=k) (L:=L) (s:=s) f C h
        (((audit_literal_slot_trace (.nil C.middle) C.tail).map
          (auditLiteralSlotValue kind g (C.tail.deg+s+1))).sum) := by
  have hb : C.tail.deg+(s+1)=C.tail.deg+s+1 := by omega
  have hc : (C.pre.deg+r)+(C.tail.deg+s+1)=n := by omega
  have hs : (Walk.nil (L:=L) C.middle).deg+C.tail.deg+s+1=C.tail.deg+s+1 := by rw [deg_nil,zero_add]
  rw [cutLinearPieceAt (k:=k) (L:=L) (r:=r) (s:=s+1)
      f (auditCupInputFace kind g) C.pre C.tail rfl hb hc h,
    ← audit_face_scan_eq_literal_trace (k:=k) (L:=L) kind g (.nil C.middle) C.tail hs] <;> rfl

#print axioms audit_left_cut_apply_zero
#print axioms audit_left_cut_apply_add
#print axioms audit_right_cut_apply_zero
#print axioms audit_right_cut_apply_add
#print axioms audit_literal_cut_fold_transport
#print axioms audit_left_cut_face_factor
#print axioms audit_right_cut_face_factor
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
