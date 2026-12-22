import HigherReconstruction.HRMarkedGeneralCupRearCut
import HigherReconstruction.HRMarkedGeneralCupOutputPiece

/-!
# The final arrow moves out of the whole true cup cut scan

For an original walk u followed by its last arrow a, scan all cuts
that leave a in the right factor. The last cut, with empty right
factor, is zero. This is the exact last-outer-face equality on the
original bounded homogeneous words, not an assertion about any
internal differential face.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

private theorem rearCutMulReindex (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (u : Walk L d y) (a : (L.hom x d).X p)
    {i j : ℤ} (hi : v.deg+u.deg+(r+s)=i) (hj : v.deg+u.deg+(r+s)=j)
    (ei : i+p=n) (ej : j+p=n) :
    L.m ei (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v u hi) a =
      L.m ej (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v u hj) a := by
  subst i
  subst j
  rfl

theorem audit_general_cup_rear_scan (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (u : Walk L d y) (a : (L.hom x d).X p)
    (h : v.deg+(u.append (.cons a (.nil x))).deg+(r+(s+1))=n) :
    twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f
      (auditCupRear (k:=k) (L:=L) (r:=s) g) v (u.append (.cons a (.nil x))) h) =
        -twist (v.deg+u.deg+(r+s))
          (L.m (show (v.deg+u.deg+(r+s))+p=n by
              rw [deg_append,deg_cons,deg_nil] at h; omega)
            (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v u rfl) a) := by
  induction u with
  | nil =>
    have ha : v.deg+(p-1+0)+(r+(s+1))=n := h
    let V := v.append (.cons a (.nil x))
    have ez : V.deg+0+(r+(s+1))=n := by
      change (v.append (.cons a (.nil x))).deg+0+(r+(s+1))=n
      rw [deg_append,deg_cons,deg_nil]
      omega
    have hz : auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f
        (auditCupRear (k:=k) (L:=L) (r:=s) g) V (.nil x) ez = 0 :=
      audit_general_cup_rear_empty_cut (k:=k) (L:=L) (r:=r) (s:=s) f g V ez
    change twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f
      (auditCupRear (k:=k) (L:=L) (r:=s) g) v (.cons a (.nil x)) ha) = _
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s+1) f _ v a (.nil x) ha,hz,add_zero]
    exact audit_general_cup_rear_cut_appended (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil _) a h
  | @cons i j p₀ b u ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append cut
    let U := u.append (.cons a (.nil x))
    let m₀ := v.deg+(Walk.cons (y:=i) (z:=j) b u).deg+(r+s)
    let m₁ := V.deg+u.deg+(r+s)
    have h₀ : v.deg+(p₀-1+U.deg)+(r+(s+1))=n := h
    have h₁ : V.deg+U.deg+(r+(s+1))=n := by
      change (v.append (.cons b (.nil i))).deg+U.deg+(r+(s+1))=n
      rw [deg_append,deg_cons,deg_nil]
      omega
    have hm : m₁=m₀ := by dsimp [m₀,m₁,V,cut]; rw [deg_append,deg_cons,deg_nil]; omega
    have e₀ : m₀+p=n := by
      dsimp [m₀]
      rw [deg_append,deg_cons,deg_cons,deg_nil] at h
      omega
    have e₁ : m₁+p=n := (congrArg (·+p) hm).trans e₀
    have Htail :
        -twist m₁ (L.m e₁ (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g V u rfl) a) =
        -twist m₀ (L.m e₀ (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g V u hm) a) :=
      congrArg Neg.neg (congrArg₂ twist hm
        (rearCutMulReindex (k:=k) (L:=L) (r:=r) (s:=s) f g V u a rfl hm e₁ e₀))
    change twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f
      (auditCupRear (k:=k) (L:=L) (r:=s) g) v (.cons b U) h₀) =
        -twist m₀ (L.m e₀ (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons b u) rfl) a)
    have Hhead : twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f
        (auditCupRear (k:=k) (L:=L) (r:=s) g) v (.cons b U) h₀) =
          -twist m₀ (L.m e₀ (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons b u) rfl) a) :=
      audit_general_cup_rear_cut_appended (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons b u) a h
    have Hnext : twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f
        (auditCupRear (k:=k) (L:=L) (r:=s) g) V U h₁) =
          -twist m₁ (L.m e₁ (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g V u rfl) a) := ih V h₁
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s+1) f _ v b U h₀,audit_cup_twist_add]
    change twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f
        (auditCupRear (k:=k) (L:=L) (r:=s) g) v (.cons b U) h₀) +
      twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f
        (auditCupRear (k:=k) (L:=L) (r:=s) g) V U h₁) = _
    rw [Hhead,Hnext,Htail,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v b u rfl,
      map_add,LinearMap.add_apply,audit_cup_twist_add]
    abel

#print axioms audit_general_cup_rear_scan
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
