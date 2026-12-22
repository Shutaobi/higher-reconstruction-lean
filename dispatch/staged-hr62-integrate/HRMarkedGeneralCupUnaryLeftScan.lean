import HigherReconstruction.HRMarkedGeneralCupUnaryPieces
import HigherReconstruction.HRMarkedGeneralCupOutputPiece
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Actual original unary face across all later cuts

Fix the same marked arrow and the original prefix before it. In these
cuts the marked arrow lies in the first factor. The scan moves ordinary
fixed arrows out of the remaining second factor but leaves that marked
slot untouched. This sums the proved left unary cut identity, including
the final empty-second-factor cut.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {p r s n : ℤ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6600

def auditUnaryLeftCupPiece (f : TermsAt L r) (g : TermsAt L s) (v : Walk L y z)
    (a : (L.hom d y).X p) (u : Walk L m d) (w : Walk L x m)
    (_h : (v.deg+(p-1+u.deg))+w.deg+(r+s)+1=n) : (L.hom x z).X n :=
  twist (s*(v.deg+(p-1+u.deg)))
    (L.m (show (v.deg+(p-1+u.deg)+r+1)+(w.deg+s)=n by omega)
      (inside f v a u (n:=v.deg+(p-1+u.deg)+r+1) rfl) (g w rfl))

def auditUnaryLeftCupScan (f : TermsAt L r) (g : TermsAt L s) (v : Walk L y z)
    (a : (L.hom d y).X p) (u : Walk L m d) (w : Walk L x m) :
    (v.deg+(p-1+u.deg))+w.deg+(r+s)+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun m w => ∀ u : Walk L m d,
      (v.deg+(p-1+u.deg))+w.deg+(r+s)+1=n → (L.hom x z).X n)
    (fun u h => auditUnaryLeftCupPiece (k:=k) (L:=L) f g v a u (.nil _) h)
    (fun b w ih u h => auditUnaryLeftCupPiece (k:=k) (L:=L) f g v a u (.cons b w) h +
      ih (u.append (.cons b (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega)) w u

private theorem unaryLeftScanCongr (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x m) {v v' : Walk L m z} {h : v.deg+w.deg+(r+s)=n}
    {h' : v'.deg+w.deg+(r+s)=n} (e : v=v') :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v' w h' := by
  subst v'
  rfl

private theorem negativeCupTwistAdd {M : Type*} [AddCommGroup M] (p : ℤ) (x y : M) :
    -twist p (x+y) = -twist p x + -twist p y := by
  rw [audit_cup_twist_add]
  abel

theorem audit_general_cup_unary_left_scan (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L m d) (w : Walk L x m)
    (h : (v.deg+(p-1+u.deg))+w.deg+(r+s)+1=n) :
    -twist (v.deg+(r+s))
      (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g
        (v.append (.cons ((L.hom d y).d p a) u)) w (n:=n)
        (by rw [deg_append,deg_cons]; omega)) =
      auditUnaryLeftCupScan (k:=k) (L:=L) f g v a u w h := by
  induction w with
  | nil =>
    exact audit_general_cup_unary_left_piece (k:=k) (L:=L) (r:=r) (s:=s) f g v a u (.nil _) h
  | @cons i j p₀ b w ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    let da := (L.hom d y).d p a
    let V := v.append (.cons da u)
    let U := u.append cut
    have hu : (v.deg+(p-1+U.deg))+w.deg+(r+s)+1=n := by
      change (v.deg+(p-1+(u.append (.cons b (.nil i))).deg))+w.deg+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have ht : (v.append (.cons da U)).deg+w.deg+(r+s)=n := by
      rw [deg_append,deg_cons]
      omega
    have e : V.deg+(p₀-1+w.deg)+(r+s)=n := by
      change (v.append (.cons da u)).deg+(p₀-1+w.deg)+(r+s)=n
      rw [deg_append,deg_cons]
      rw [deg_cons] at h
      omega
    have ev : V.append cut = v.append (.cons da U) :=
      audit_cup_slot_append_assoc v (.cons da u) cut
    have et : (V.append cut).deg+w.deg+(r+s)=n :=
      (congrArg (fun b : Walk L i z => b.deg+w.deg+(r+s)) ev).trans ht
    have Hscan : auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (V.append cut) w et =
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.cons da U)) w ht :=
      unaryLeftScanCongr (k:=k) (L:=L) (r:=r) (s:=s) f g w ev
    change -twist (v.deg+(r+s))
      (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g V (.cons b w) e) =
      auditUnaryLeftCupPiece (k:=k) (L:=L) f g v a u (.cons b w) h +
        auditUnaryLeftCupScan (k:=k) (L:=L) f g v a U w hu
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g V b w e,negativeCupTwistAdd,
      Hscan]
    exact congrArg₂ (·+·)
      (audit_general_cup_unary_left_piece (k:=k) (L:=L) (r:=r) (s:=s) f g v a u (.cons b w) h)
      (ih U hu)

#print axioms audit_general_cup_unary_left_scan
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
