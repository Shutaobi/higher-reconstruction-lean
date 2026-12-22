import HigherReconstruction.DiagonalWalkClosed

/-!
# Actual relative signed faces along a strict original graph leg

The input arrows and their differential/composition are in L,
while each cochain coefficient and the exterior actions land in
the exact pushed hom M(Fx,Fy). Pulling an M cochain back as
relative terms retains every actual original RHS coefficient.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d e : S} {p q r n : ℤ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800

abbrev AuditAlongTerms (r : ℤ) :=
  ∀ {x y : S} {n : ℤ} (w : Walk L x y), w.deg+r=n → (M.hom (F.obj x) (F.obj y)).X n

def auditAlongFromTarget (f : TermsAt M r) : AuditAlongTerms F r :=
  fun w h => f (w.map F) (by rw [deg_map,h])

def auditAlongFront (f : AuditAlongTerms F r) (u : Walk L x y) :
    u.deg+r+1=n → (M.hom (F.obj x) (F.obj y)).X n :=
  Walk.rec (motive:=fun y v => v.deg+r+1=n → (M.hom (F.obj x) (F.obj y)).X n)
    (fun _ => 0)
    (fun {d y p} a v _ h =>
      twist (r*(p-1)) (M.m (by rw [deg_cons] at h; omega) (F.push d y p a) (f v rfl))) u

def auditAlongSlot (f : AuditAlongTerms F r) (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r=n) (a : (L.hom d y).X p) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  f (v.append (.cons a u)) (by rw [deg_append,deg_cons,h])

def auditAlongInside (f : AuditAlongTerms F r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) : (M.hom (F.obj x) (F.obj z)).X n :=
  -twist (v.deg+r) (auditAlongSlot F f v u (by omega) ((L.hom d y).d p a))

def auditAlongCollapse (f : AuditAlongTerms F r) (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom e d).X q) (u : Walk L x e) (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  twist (v.deg+r+(p-1)) (auditAlongSlot F f v u (p:=p+q) (by omega) (L.m rfl a b))

def auditAlongFinal (f : AuditAlongTerms F r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) : (M.hom (F.obj x) (F.obj z)).X n :=
  -twist (v.deg+r) (M.m (by omega) (f v rfl) (F.push x y p a))

def auditAlongFollowing (f : AuditAlongTerms F r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) : v.deg+(p-1+u.deg)+r+1=n → (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun d u => (L.hom d y).X p →
      v.deg+(p-1+u.deg)+r+1=n → (M.hom (F.obj x) (F.obj z)).X n)
    (fun a h => auditAlongFinal F f v a h)
    (fun b u _ a h => auditAlongCollapse F f v a b u h) u a

def auditAlongScan (f : AuditAlongTerms F r) (v : Walk L y z) (u : Walk L x y) :
    v.deg+u.deg+r+1=n → (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun y u => ∀ v : Walk L y z,
      v.deg+u.deg+r+1=n → (M.hom (F.obj x) (F.obj z)).X n)
    (fun _ _ => 0)
    (fun a u ih v h => auditAlongInside F f v a u h + auditAlongFollowing F f v a u h +
      ih (v.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h; omega)) u v

def auditAlongRhs (f : AuditAlongTerms F r) (u : Walk L x y) (h : u.deg+r+1=n) :
    (M.hom (F.obj x) (F.obj y)).X n :=
  auditAlongFront F f u h + auditAlongScan F f (.nil y) u (by rw [deg_nil,zero_add,h])

theorem audit_along_front_read (f : TermsAt M r) (u : Walk L x y) (h : u.deg+r+1=n) :
    auditAlongFront F (auditAlongFromTarget F f) u h = front f (u.map F) (by rw [deg_map,h]) := by
  cases u with
  | nil => rfl
  | @cons i j p a u =>
    change twist (r*(p-1)) (M.m _ (F.push i j p a) (f (u.map F) _)) =
      twist (r*(p-1)) (M.m _ (F.push i j p a) (f (u.map F) _))
    exact congrArg (twist _) (mright f (u.map F) (F.push i j p a))

theorem audit_along_inside_read (f : TermsAt M r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    auditAlongInside F (auditAlongFromTarget F f) v a u h =
      inside f (v.map F) (F.push d y p a) (u.map F) (by rw [deg_map,deg_map,h]) := by
  unfold auditAlongInside inside auditAlongSlot Slot auditAlongFromTarget
  simp only [map_append,map_cons,deriv_map,deg_map]

theorem audit_along_collapse_read (f : TermsAt M r) (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom e d).X q) (u : Walk L x e) (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    auditAlongCollapse F (auditAlongFromTarget F f) v a b u h =
      collapse f (v.map F) (F.push d y p a) (F.push e d q b) (u.map F)
        (by rw [deg_map,deg_map,h]) := by
  unfold auditAlongCollapse collapse auditAlongSlot Slot auditAlongFromTarget
  simp only [map_append,map_cons,mul_map,deg_map]

theorem audit_along_final_read (f : TermsAt M r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    auditAlongFinal F (auditAlongFromTarget F f) v a h =
      finalFace f (v.map F) (F.push x y p a) (by rw [deg_map,h]) := by
  unfold auditAlongFinal finalFace auditAlongFromTarget
  apply congrArg Neg.neg
  exact congrArg₂ twist (by rw [deg_map]) (mleft f (v.map F) (F.push x y p a))

theorem audit_along_following_read (f : TermsAt M r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    auditAlongFollowing F (auditAlongFromTarget F f) v a u h =
      following f (v.map F) (F.push d y p a) (u.map F) (by rw [deg_map,deg_map,h]) := by
  cases u with
  | nil => exact audit_along_final_read F f v a h
  | cons b u => exact audit_along_collapse_read F f v a b u h

private theorem auditAlongScanCons (f : AuditAlongTerms F r) (v : Walk L y z)
    (a : (L.hom d y).X p) (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    auditAlongScan F f v (.cons a u) h =
      auditAlongInside F f v a u h + auditAlongFollowing F f v a u h +
        auditAlongScan F f (v.append (.cons a (.nil d))) u
          (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

theorem audit_along_scan_read (f : TermsAt M r) (v : Walk L y z) (u : Walk L x y)
    (h : v.deg+u.deg+r+1=n) :
    auditAlongScan F (auditAlongFromTarget F f) v u h =
      scan f (v.map F) (u.map F) (by rw [deg_map,deg_map,h]) := by
  induction u with
  | nil => rfl
  | @cons i j p a u ih =>
    rw [auditAlongScanCons,audit_along_inside_read,audit_along_following_read,ih]
    exact congrArg (_ + ·) (scan_congr _ _ (map_append _ _ _))

theorem audit_along_rhs_read (f : TermsAt M r) (u : Walk L x y) (h : u.deg+r+1=n) :
    auditAlongRhs F (auditAlongFromTarget F f) u h =
      rhs f (u.map F) (by rw [deg_map,h]) := by
  rw [auditAlongRhs,rhs,audit_along_front_read,audit_along_scan_read]
  rfl

#print axioms audit_along_front_read
#print axioms audit_along_inside_read
#print axioms audit_along_collapse_read
#print axioms audit_along_final_read
#print axioms audit_along_following_read
#print axioms audit_along_scan_read
#print axioms audit_along_rhs_read
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
