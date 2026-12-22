import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Partition the original cup scan at a fixed prefix

Scan only the cuts strictly within u while retaining the very same
remaining w. The full scan of u followed by w splits into this true
partial scan and the later cuts beginning at the reached prefix.
The marked-arrow corollary separates cuts before and after a real
letter without reordering or losing either empty endpoint.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {p r s n : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

def auditCupScanTo (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (u : Walk L d y) (w : Walk L x d) :
    v.deg+(u.deg+w.deg)+(r+s)=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y u => ∀ v : Walk L y z,
      v.deg+(u.deg+w.deg)+(r+s)=n → (L.hom x z).X n)
    (fun _ _ => 0)
    (fun a u ih v h =>
      auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v ((Walk.cons a u).append w)
        (by rw [deg_append]; exact h) +
      ih (v.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega)) u v

theorem audit_cup_scan_to_cons (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom m y).X p) (u : Walk L d m) (w : Walk L x d)
    (h : v.deg+((p-1+u.deg)+w.deg)+(r+s)=n) :
    auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a u) w h =
      auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a (u.append w))
        (by rw [deg_cons,deg_append]; omega) +
      auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.cons a (.nil m))) u w
        (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

private theorem splitCupScanPrefixCongr (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x d) {v v' : Walk L d z} {h : v.deg+w.deg+(r+s)=n}
    {h' : v'.deg+w.deg+(r+s)=n} (ev : v=v') :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v' w h' := by
  subst v'
  rfl

private theorem auditScanAppendRightNil (v : Walk L y z) : v.append (.nil y) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,ih]

theorem audit_cup_scan_partition (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (u : Walk L d y) (w : Walk L x d)
    (h : v.deg+(u.deg+w.deg)+(r+s)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (u.append w)
      (n:=n) (by rw [deg_append]; exact h) =
      auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g v u w h +
        auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append u) w
          (n:=n) (by rw [deg_append]; omega) := by
  induction u with
  | nil =>
    have h₀ : v.deg+w.deg+(r+s)=n := by simpa only [deg_nil,zero_add] using h
    have hv : (v.append (.nil d)).deg+w.deg+(r+s)=n := by
      rw [deg_append,deg_nil,add_zero]
      exact h₀
    have C := splitCupScanPrefixCongr (k:=k) (L:=L) (r:=r) (s:=s) f g w
      (h:=hv) (h':=h₀) (auditScanAppendRightNil v)
    change auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h₀ =
      0+auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.nil d)) w hv
    rw [C,zero_add]
  | @cons i j p₀ a u ih =>
    let cut := Walk.cons (y:=i) (z:=j) a (.nil i)
    have hw : v.deg+(p₀-1+(u.append w).deg)+(r+s)=n := by
      rw [deg_append]
      rw [deg_cons] at h
      omega
    have hu : (v.append cut).deg+(u.deg+w.deg)+(r+s)=n := by
      change (v.append (.cons a (.nil i))).deg+(u.deg+w.deg)+(r+s)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have eP : ((v.append cut).append u).deg+w.deg+(r+s)=n := by rw [deg_append]; omega
    have eQ : (v.append (.cons a u)).deg+w.deg+(r+s)=n := by
      rw [deg_append,deg_cons]
      rw [deg_cons] at h
      omega
    have eqPaths : (v.append cut).append u = v.append (.cons a u) :=
      audit_cup_slot_append_assoc v cut u
    have C := splitCupScanPrefixCongr (k:=k) (L:=L) (r:=r) (s:=s) f g w
      (h:=eP) (h':=eQ) eqPaths
    change auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a (u.append w)) hw =
      auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a u) w h +
        auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.cons a u)) w eQ
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v a (u.append w) hw,
      ih (v.append cut) hu,audit_cup_scan_to_cons (k:=k) (L:=L) (r:=r) (s:=s) f g v a u w h,C,
      add_assoc]

#print axioms audit_cup_scan_to_cons
#print axioms audit_cup_scan_partition
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
