import HigherReconstruction.HRMarkedGeneralCupFaceSplit
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# The original rear scan reads the literal last arrow

For a composable walk written as u followed by the true last arrow,
every earlier rear summand of the same scan is exactly zero. The
surviving term is finalFace on the original prefix concatenation.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {p q r n : ℤ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500

private theorem rearFaceAppendedOne_zero (f : TermsAt L r) (v : Walk L m z)
    (b : (L.hom d m).X q) (u : Walk L y d) (a : (L.hom x y).X p)
    (h : v.deg+(q-1+(u.append (.cons a (.nil x))).deg)+r+1=n) :
    auditRearFace (k:=k) (L:=L) f v b (u.append (.cons a (.nil x))) h = 0 := by
  cases u <;> rfl

private theorem rearFinalPrefixCongr (f : TermsAt L r) (a : (L.hom x y).X p)
    {v v' : Walk L y z} {h : v.deg+(p-1+0)+r+1=n}
    {h' : v'.deg+(p-1+0)+r+1=n} (e : v=v') :
    finalFace f v a h = finalFace f v' a h' := by
  subst v'
  rfl

private theorem rearScanAppendRightNil (v : Walk L y z) : v.append (.nil y) = v := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [append_cons,ih]

theorem audit_rear_scan_appended_one (f : TermsAt L r) (v : Walk L m z)
    (u : Walk L y m) (a : (L.hom x y).X p)
    (h : v.deg+(u.append (.cons a (.nil x))).deg+r+1=n) :
    auditFaceScan (k:=k) (L:=L) .rear f v (u.append (.cons a (.nil x))) h =
      finalFace f (v.append u) a
        (by rw [deg_append]; rw [deg_append,deg_cons,deg_nil] at h; omega) := by
  induction u with
  | nil =>
    have h₀ : v.deg+(p-1+0)+r+1=n := by simpa only [append_nil,deg_cons,deg_nil] using h
    have ep : v.append (.nil y) = v := rearScanAppendRightNil v
    have hv : (v.append (.nil y)).deg+(p-1+0)+r+1=n := by
      rw [deg_append,deg_nil,add_zero]
      exact h₀
    change finalFace f v a h₀+0 = finalFace f (v.append (.nil y)) a hv
    rw [add_zero]
    exact rearFinalPrefixCongr (k:=k) (L:=L) f a ep.symm
  | @cons i j p₀ b u ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    have ha : v.deg+(p₀-1+(u.append (.cons a (.nil x))).deg)+r+1=n := h
    have h' : (v.append cut).deg+(u.append (.cons a (.nil x))).deg+r+1=n := by
      change (v.append (.cons b (.nil i))).deg+(u.append (.cons a (.nil x))).deg+r+1=n
      rw [deg_append,deg_cons,deg_nil]
      omega
    have hu : (u.append (.cons a (.nil x))).deg=u.deg+(p-1+0) := by
      rw [deg_append,deg_cons,deg_nil]
    have h₁ : ((v.append cut).append u).deg+(p-1+0)+r+1=n := by
      rw [deg_append]
      rw [hu] at h'
      omega
    have h₂ : (v.append (.cons b u)).deg+(p-1+0)+r+1=n := by
      rw [deg_append,deg_cons]
      rw [hu] at ha
      omega
    change auditFaceScan (k:=k) (L:=L) .rear f v
      (.cons b (u.append (.cons a (.nil x)))) ha = finalFace f (v.append (.cons b u)) a h₂
    rw [audit_face_scan_cons (k:=k) (L:=L) .rear f v b (u.append (.cons a (.nil x))) ha]
    change auditRearFace (k:=k) (L:=L) f v b (u.append (.cons a (.nil x))) ha +
      auditFaceScan (k:=k) (L:=L) .rear f (v.append cut) (u.append (.cons a (.nil x))) h' =
      finalFace f (v.append (.cons b u)) a h₂
    rw [rearFaceAppendedOne_zero,zero_add,ih (v.append cut) h']
    exact rearFinalPrefixCongr (k:=k) (L:=L) f a (h:=h₁) (h':=h₂)
      (audit_cup_slot_append_assoc v cut u)

def auditCupRear (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {_ y n'} w h => auditFaceScan (k:=k) (L:=L) .rear f (.nil y) w (n:=n')
    (by rw [deg_nil,zero_add]; omega)

theorem audit_cup_rear_appended_one (f : TermsAt L r) (u : Walk L y z)
    (a : (L.hom x y).X p) (h : (u.append (.cons a (.nil x))).deg+(r+1)=n) :
    auditCupRear (k:=k) (L:=L) (r:=r) f (u.append (.cons a (.nil x))) h =
      finalFace f u a
        (by rw [deg_append,deg_cons,deg_nil] at h; omega) := by
  have hn : (Walk.nil (L:=L) z).deg+(u.append (.cons a (.nil x))).deg+r+1=n := by
    rw [deg_nil,zero_add]
    omega
  exact audit_rear_scan_appended_one (k:=k) (L:=L) f (.nil z) u a hn

theorem audit_cup_rear_empty (f : TermsAt L r) (x : S) (h : 0+(r+1)=n) :
    auditCupRear (k:=k) (L:=L) (r:=r) f (.nil x) h = 0 := rfl

#print axioms audit_rear_scan_appended_one
#print axioms audit_cup_rear_appended_one
#print axioms audit_cup_rear_empty
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
