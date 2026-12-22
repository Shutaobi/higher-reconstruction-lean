import HigherReconstruction.HRMarkedGeneralLiteralSlotTrace
import HigherReconstruction.HRMarkedGeneralCupFaceSplit

/-!
# Literal list traces for the two original scan sums

The cut enumeration contains exactly the original prefix/suffix
objects and walks. The marked-slot enumeration uses the original
arrow. The two scalar folds are proved to be the existing cup scan
and original face scan respectively, with the actual equality of
degrees proved at each term. No assertion about exchanging their
order is included.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

structure AuditLiteralCut (L : Table.{u,v,w} k S) (x z : S) where
  middle : S
  pre : Walk L middle z
  tail : Walk L x middle

def audit_literal_cut_trace (v : Walk L y z) (w : Walk L x y) : List (AuditLiteralCut L x z) :=
  Walk.rec (motive:=fun y _ => Walk L y z → List (AuditLiteralCut L x z))
    (fun v => [⟨x,v,.nil x⟩])
    (fun {i j _p} a w ih v =>
      (⟨j,v,.cons a w⟩ : AuditLiteralCut L x z) :: ih (v.append (.cons a (.nil i)))) w v

def auditLiteralCutValue (f : TermsAt L r) (g : TermsAt L s)
    (n : ℤ) (C : AuditLiteralCut L x z) : (L.hom x z).X n :=
  if e : C.pre.deg+C.tail.deg+(r+s)=n then
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g C.pre C.tail e
  else 0

def auditLiteralSlotValue (kind : AuditInputFace) (f : TermsAt L r)
    (n : ℤ) (C : AuditLiteralSlot L x z) : (L.hom x z).X n :=
  if e : C.pre.deg+(C.gr-1+C.tail.deg)+r+1=n then
    auditFaceAt (k:=k) (L:=L) kind f C.pre C.arrow C.tail e
  else 0

theorem audit_cup_scan_eq_literal_trace (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      ((audit_literal_cut_trace v w).map (auditLiteralCutValue f g n)).sum := by
  induction w with
  | nil =>
    have hh : auditLiteralCutValue (k:=k) (L:=L) f g n (⟨x,v,.nil x⟩ : AuditLiteralCut L x z) =
        auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil x) h := by
      change (if e : v.deg+(Walk.nil (L:=L) x).deg+(r+s)=n then
        auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil x) e else 0) = _
      rw [dif_pos h]
    change auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil x) h =
      auditLiteralCutValue (k:=k) (L:=L) f g n (⟨x,v,.nil x⟩ : AuditLiteralCut L x z)+0
    rw [hh,add_zero]
  | @cons i j p a w ih =>
    let V := v.append (.cons (y:=i) (z:=j) a (.nil i))
    have ht : V.deg+w.deg+(r+s)=n := by
      change (v.append (.cons a (.nil i))).deg+w.deg+(r+s)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have hh : auditLiteralCutValue (k:=k) (L:=L) f g n (⟨j,v,.cons a w⟩ : AuditLiteralCut L x z) =
        auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) h := by
      change (if e : v.deg+(Walk.cons a w).deg+(r+s)=n then
        auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) e else 0) = _
      rw [dif_pos h]
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v a w h]
    change auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) h +
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g V w ht =
        auditLiteralCutValue (k:=k) (L:=L) f g n (⟨j,v,.cons a w⟩ : AuditLiteralCut L x z) +
          ((audit_literal_cut_trace V w).map (auditLiteralCutValue f g n)).sum
    rw [hh,ih V ht]

theorem audit_face_scan_eq_literal_trace (kind : AuditInputFace) (f : TermsAt L r)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+r+1=n) :
    auditFaceScan (k:=k) (L:=L) kind f v w h =
      ((audit_literal_slot_trace v w).map (auditLiteralSlotValue kind f n)).sum := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    let V := v.append (.cons (y:=i) (z:=j) a (.nil i))
    have ht : V.deg+w.deg+r+1=n := by
      change (v.append (.cons a (.nil i))).deg+w.deg+r+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have hh : auditLiteralSlotValue (k:=k) (L:=L) kind f n
        (⟨i,j,p,v,a,w⟩ : AuditLiteralSlot L x z) =
        auditFaceAt (k:=k) (L:=L) kind f v a w h := by
      have he : v.deg+(p-1+w.deg)+r+1=n := h
      change (if e : v.deg+(p-1+w.deg)+r+1=n then
        auditFaceAt (k:=k) (L:=L) kind f v a w e else 0) = _
      rw [dif_pos he]
    rw [audit_face_scan_cons (k:=k) (L:=L) kind f v a w h]
    change auditFaceAt (k:=k) (L:=L) kind f v a w h +
      auditFaceScan (k:=k) (L:=L) kind f V w ht =
        auditLiteralSlotValue (k:=k) (L:=L) kind f n (⟨i,j,p,v,a,w⟩ : AuditLiteralSlot L x z) +
          ((audit_literal_slot_trace V w).map (auditLiteralSlotValue kind f n)).sum
    rw [hh,ih V ht]

#print axioms audit_cup_scan_eq_literal_trace
#print axioms audit_face_scan_eq_literal_trace
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
