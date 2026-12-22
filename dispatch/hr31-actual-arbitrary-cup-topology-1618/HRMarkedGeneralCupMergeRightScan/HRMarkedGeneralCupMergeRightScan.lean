import HigherReconstruction.HRMarkedGeneralCupScanPartition
import HigherReconstruction.HRMarkedGeneralCupMergePieces
import HigherReconstruction.HRMarkedGeneralCupOutputPiece

/-!
# Exact earlier cuts for an adjacent merge with both arrows on the right

The original partial scan stops strictly before the marked adjacent
pair. Advancing any fixed preceding arrow leaves the true merged
pair, and its suspended offset in the whole original word, unchanged.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m o : S} {p q r s n : ℤ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6700

def auditMergeRightCupPiece (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o)
    (_h : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n) : (L.hom x z).X n :=
  twist r (twist ((s+1)*v.deg)
    (L.m (show (v.deg+r)+(u.deg+(p-1+(q-1+w.deg))+s+1)=n by omega) (f v rfl)
      (collapse g u a b₀ w (n:=u.deg+(p-1+(q-1+w.deg))+s+1) rfl)))

def auditMergeRightCupScanTo (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o) :
    v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun m u => ∀ v : Walk L m z,
      v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n → (L.hom x z).X n)
    (fun _ _ => 0)
    (fun b u ih v h => auditMergeRightCupPiece (k:=k) (L:=L) f g v (.cons b u) a b₀ w h +
      ih (v.append (.cons b (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega)) u v

theorem audit_general_cup_merge_right_scan_to (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o)
    (h : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n) :
    twist (v.deg+u.deg+(r+s)+(p-1))
      (auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g v u
        (.cons (L.m (rfl : p+q=p+q) a b₀) w) (n:=n) (by rw [deg_cons]; omega)) =
      auditMergeRightCupScanTo (k:=k) (L:=L) f g v u a b₀ w h := by
  induction u with
  | nil =>
    change twist (v.deg+0+(r+s)+(p-1)) (0 : (L.hom x z).X n) = 0
    rw [DiagonalEnriched.twist_zero]
  | @cons i j p₀ b u ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append cut
    let da := L.m (rfl : p+q=p+q) a b₀
    let W := Walk.cons da w
    have h₁ : V.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      change (v.append (.cons b (.nil i))).deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have ht : V.deg+(u.deg+W.deg)+(r+s)=n := by
      change V.deg+(u.deg+(Walk.cons da w).deg)+(r+s)=n
      rw [deg_cons]
      omega
    have he : v.deg+((p₀-1+u.deg)+W.deg)+(r+s)=n := by
      change v.deg+((p₀-1+u.deg)+(Walk.cons da w).deg)+(r+s)=n
      rw [deg_cons]
      rw [deg_cons] at h
      omega
    have eDeg : v.deg+(Walk.cons b u).deg=V.deg+u.deg := by
      change v.deg+(Walk.cons b u).deg=(v.append (.cons b (.nil i))).deg+u.deg
      rw [deg_cons,deg_append,deg_cons,deg_nil]
      omega
    have Htail :
        twist (v.deg+(Walk.cons b u).deg+(r+s)+(p-1))
          (auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g V u W ht) =
          auditMergeRightCupScanTo (k:=k) (L:=L) f g V u a b₀ w h₁ :=
      (congrArg (fun j => twist (j+(r+s)+(p-1))
        (auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g V u W ht)) eDeg).trans (ih V h₁)
    change twist (v.deg+(Walk.cons b u).deg+(r+s)+(p-1))
      (auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons b u) W he) =
      auditMergeRightCupPiece (k:=k) (L:=L) f g v (.cons b u) a b₀ w h +
        auditMergeRightCupScanTo (k:=k) (L:=L) f g V u a b₀ w h₁
    rw [audit_cup_scan_to_cons (k:=k) (L:=L) (r:=r) (s:=s) f g v b u W he,
      audit_cup_twist_add,Htail]
    exact congrArg (· + auditMergeRightCupScanTo (k:=k) (L:=L) f g V u a b₀ w h₁)
      (audit_general_cup_merge_right_piece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons b u) a b₀ w h)

#print axioms audit_general_cup_merge_right_scan_to
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
