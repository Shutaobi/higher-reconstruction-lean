import HigherReconstruction.HRMarkedGeneralCupFrontPiece
import HigherReconstruction.HRMarkedGeneralCupOutputPiece
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# The actual first outer face commutes across every nonempty prefix cut

Starting with a literal leftmost arrow, no subsequent cut changes
that arrow. The native cut identity pulls it out of the whole scan,
including the empty remainder. The separate empty-prefix cut is not
counted in this lemma.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

private theorem frontMulScanReindex (f : TermsAt L r) (g : TermsAt L s)
    (a : (L.hom d z).X p) (v : Walk L y d) (w : Walk L x y)
    {i j : ℤ} (ha : v.deg+w.deg+(r+s)=i) (hb : v.deg+w.deg+(r+s)=j)
    (ea : p+i=n) (eb : p+j=n) :
    L.m ea a (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w ha) =
      L.m eb a (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w hb) := by
  subst i
  subst j
  rfl

theorem audit_general_cup_front_cons_scan (f : TermsAt L r) (g : TermsAt L s)
    (a : (L.hom d z).X p) (v : Walk L y d) (w : Walk L x y)
    (h : (p-1+v.deg)+w.deg+(r+1+s)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupFront (k:=k) (L:=L) (r:=r) f)
      g (.cons a v) w h =
      twist ((r+s)*(p-1))
        (L.m (show p+(v.deg+w.deg+(r+s))=n by omega) a
          (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w rfl)) := by
  induction w with
  | nil => exact audit_general_cup_front_piece (k:=k) (L:=L) (r:=r) (s:=s) f g a v (.nil _) h
  | @cons i j p₀ b w ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append cut
    let m := v.deg+(Walk.cons (y:=i) (z:=j) b w).deg+(r+s)
    have ha : (Walk.cons a v).deg+(p₀-1+w.deg)+(r+1+s)=n := h
    have hm : v.deg+(p₀-1+w.deg)+(r+s)=m := rfl
    have hV : (p-1+V.deg)+w.deg+(r+1+s)=n := by
      change (p-1+(v.append (.cons b (.nil i))).deg)+w.deg+(r+1+s)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have em : p+m=n := by
      change p+(v.deg+(Walk.cons b w).deg+(r+s))=n
      rw [deg_cons] at h ⊢
      omega
    have eV : p+(V.deg+w.deg+(r+s))=n := by omega
    have mV : V.deg+w.deg+(r+s)=m := by
      change (v.append (.cons b (.nil i))).deg+w.deg+(r+s)=
        v.deg+(Walk.cons b w).deg+(r+s)
      rw [deg_append,deg_cons,deg_cons,deg_nil]
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r+1) (s:=s) _ g (.cons a v) b w ha,
      audit_general_cup_front_piece (k:=k) (L:=L) (r:=r) (s:=s) f g a v (.cons b w) h]
    change twist ((r+s)*(p-1)) (L.m em a (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s)
      f g v (.cons b w) rfl)) + auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s)
        (auditCupFront (k:=k) (L:=L) (r:=r) f) g (.cons a V) w hV =
          twist ((r+s)*(p-1)) (L.m em a (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s)
            f g v (.cons b w) hm))
    rw [ih V hV,audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v b w hm,
      map_add,audit_cup_twist_add]
    exact congrArg₂ (·+·) rfl (congrArg (twist ((r+s)*(p-1)))
      (frontMulScanReindex (k:=k) (L:=L) f g a V w rfl mV eV em))

#print axioms audit_general_cup_front_cons_scan
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
