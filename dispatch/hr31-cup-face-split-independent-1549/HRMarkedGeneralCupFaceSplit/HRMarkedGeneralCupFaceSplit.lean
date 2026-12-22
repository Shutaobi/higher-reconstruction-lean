import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# Exact partition of the actual Walk differential scan

The original scan retains its literal prefix. Split its summands
into unary differentiations, adjacent merges, and the only rear
outer face. These are on the same homogeneous walks and carry the
original signs from inside/collapse/finalFace.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r n : ℤ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

def auditMergeFace (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d) :
    v.deg+(p-1+w.deg)+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun d w => (L.hom d y).X p → v.deg+(p-1+w.deg)+r+1=n →
      (L.hom x z).X n)
    (fun _ _ => 0) (fun b w _ a h => collapse f v a b w h) w a

def auditRearFace (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d) :
    v.deg+(p-1+w.deg)+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun d w => (L.hom d y).X p → v.deg+(p-1+w.deg)+r+1=n →
      (L.hom x z).X n)
    (fun a h => finalFace f v a h) (fun _ _ _ _ _ => 0) w a

theorem audit_following_real_faces (f : TermsAt L r)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(p-1+w.deg)+r+1=n) :
    following f v a w h = auditMergeFace (k:=k) (L:=L) f v a w h +
      auditRearFace (k:=k) (L:=L) f v a w h := by
  cases w with
  | nil =>
    change finalFace f v a h = 0+finalFace f v a h
    exact (zero_add _).symm
  | cons b w =>
    change collapse f v a b w h = collapse f v a b w h+0
    exact (add_zero _).symm

inductive AuditInputFace
  | unary
  | merge
  | rear

def auditFaceAt (kind : AuditInputFace) (f : TermsAt L r) (v : Walk L y z)
    (a : (L.hom d y).X p) (w : Walk L x d) (h : v.deg+(p-1+w.deg)+r+1=n) :
    (L.hom x z).X n :=
  match kind with
  | .unary => inside f v a w h
  | .merge => auditMergeFace (k:=k) (L:=L) f v a w h
  | .rear => auditRearFace (k:=k) (L:=L) f v a w h

def auditFaceScan (kind : AuditInputFace) (f : TermsAt L r) (v : Walk L y z) (w : Walk L x y) :
    v.deg+w.deg+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y w => ∀ v : Walk L y z, v.deg+w.deg+r+1=n → (L.hom x z).X n)
    (fun _ _ => 0)
    (fun a w ih v h => auditFaceAt (k:=k) (L:=L) kind f v a w h +
      ih (v.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega)) w v

theorem audit_face_scan_cons (kind : AuditInputFace) (f : TermsAt L r)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(p-1+w.deg)+r+1=n) :
    auditFaceScan (k:=k) (L:=L) kind f v (.cons a w) h =
      auditFaceAt (k:=k) (L:=L) kind f v a w h +
        auditFaceScan (k:=k) (L:=L) kind f (v.append (.cons a (.nil d))) w
          (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

theorem audit_scan_real_face_partition (f : TermsAt L r) (v : Walk L y z) (w : Walk L x y)
    (h : v.deg+w.deg+r+1=n) :
    scan f v w h =
      auditFaceScan (k:=k) (L:=L) .unary f v w h +
      auditFaceScan (k:=k) (L:=L) .merge f v w h +
      auditFaceScan (k:=k) (L:=L) .rear f v w h := by
  induction w with
  | nil => change (0 : (L.hom x z).X n) = 0+0+0; simp
  | @cons i j p a w ih =>
    have ht : (v.append (.cons (y:=i) (z:=j) a (.nil i))).deg+w.deg+r+1=n := by
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    rw [scan_cons,audit_following_real_faces (k:=k) (L:=L),
      ih (v.append (.cons (y:=i) (z:=j) a (.nil i))) ht,
      audit_face_scan_cons (k:=k) (L:=L) .unary,
      audit_face_scan_cons (k:=k) (L:=L) .merge,
      audit_face_scan_cons (k:=k) (L:=L) .rear]
    unfold auditFaceAt
    abel

theorem audit_rhs_real_face_partition (f : TermsAt L r) (w : Walk L x y) (h : w.deg+r+1=n) :
    rhs f w h =
      front f w h +
        (auditFaceScan (k:=k) (L:=L) .unary f (.nil y) w (by rw [deg_nil,zero_add,h]) +
          auditFaceScan (k:=k) (L:=L) .merge f (.nil y) w (by rw [deg_nil,zero_add,h]) +
          auditFaceScan (k:=k) (L:=L) .rear f (.nil y) w (by rw [deg_nil,zero_add,h])) :=
  congrArg (front f w h + ·) (audit_scan_real_face_partition (k:=k) (L:=L) f (.nil y) w
    (by rw [deg_nil,zero_add,h]))

#print axioms audit_following_real_faces
#print axioms audit_face_scan_cons
#print axioms audit_scan_real_face_partition
#print axioms audit_rhs_real_face_partition
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
