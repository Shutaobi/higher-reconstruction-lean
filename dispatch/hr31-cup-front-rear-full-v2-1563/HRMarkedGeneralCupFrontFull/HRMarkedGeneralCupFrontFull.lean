import HigherReconstruction.HRMarkedGeneralCupFrontScan

/-!
# Full first outer face compatibility on the original Walk

The actual empty first cut is zero for the front face. All the
remaining cuts start with the same first arrow, handled by the
proved nonempty-prefix scan. This closes the global front term
of the differential, not the rear or internal scans.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200

private theorem frontFullPieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j) (ec : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j
  rfl

theorem audit_general_cup_front_empty_cut (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x y) (h : 0+w.deg+(r+1+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s)
      (auditCupFront (k:=k) (L:=L) (r:=r) f) g (.nil y) w h = 0 := by
  have em : (r+1)+(w.deg+s)=n := by omega
  have ev : (Walk.nil (L:=L) y).deg+(r+1)=r+1 := by rw [deg_nil,zero_add]
  have hf : auditCupFront (k:=k) (L:=L) (r:=r) f (.nil y) (n:=r+1) ev = 0 :=
    front_nil f (by omega)
  rw [frontFullPieceAt (k:=k) (L:=L) (r:=r+1) (s:=s)
    (auditCupFront (k:=k) (L:=L) (r:=r) f) g (.nil y) w ev rfl em h,
    hf,map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero]

private theorem frontMulInitialCut (f : TermsAt L r) (g : TermsAt L s)
    (a : (L.hom y z).X p) (w : Walk L x y) {i j : ℤ}
    (e : (Walk.nil (L:=L) y).deg+w.deg+(r+s)=i)
    (e' : (Walk.nil (L:=L) y).deg+w.deg+(r+s)=j) (h : p+i=n) (h' : p+j=n) :
    L.m h a (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil y) w e) =
      L.m h' a (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil y) w e') := by
  subst i
  subst j
  rfl

theorem audit_general_walk_cup_front (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x y) (h : w.deg+(r+s)+1=n) :
    front (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) w h =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s)
        (auditCupFront (k:=k) (L:=L) (r:=r) f) g w (n:=n) (by omega) := by
  cases w with
  | nil =>
    have hn : 0+(r+s)+1=n := h
    have h₀ : 0+(Walk.nil (L:=L) x).deg+(r+1+s)=n := by rw [deg_nil]; omega
    change 0 = auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s)
      (auditCupFront (k:=k) (L:=L) (r:=r) f) g (.nil x) (.nil x) h₀
    exact (audit_general_cup_front_empty_cut (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil x) h₀).symm
  | @cons i j p₀ a w =>
    let m := w.deg+(r+s)
    have em : p₀+m=n := by dsimp [m]; rw [deg_cons] at h; omega
    have h₀ : 0+(p₀-1+w.deg)+(r+1+s)=n := by rw [deg_cons] at h; omega
    have htail : (p₀-1+(Walk.nil (L:=L) i).deg)+w.deg+(r+1+s)=n := by
      rw [deg_nil]
      rw [deg_cons] at h
      omega
    have e :
        (Walk.nil (L:=L) i).deg+w.deg+(r+s)=m := by
      change 0+w.deg+(r+s)=w.deg+(r+s)
      rw [zero_add]
    have e' : p₀+((Walk.nil (L:=L) i).deg+w.deg+(r+s))=n := by
      rw [deg_nil,zero_add]
      exact em
    change twist ((r+s)*(p₀-1)) (L.m em a (auditCupScan (k:=k) (L:=L)
      (r:=r) (s:=s) f g (.nil i) w e)) =
        auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s)
          (auditCupFront (k:=k) (L:=L) (r:=r) f) g (.nil _) (.cons a w) h₀
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r+1) (s:=s)
        (auditCupFront f) g (.nil _) a w h₀,
      audit_general_cup_front_empty_cut (k:=k) (L:=L) (r:=r) (s:=s) f g (.cons a w) h₀,
      zero_add]
    have H := audit_general_cup_front_cons_scan (k:=k) (L:=L) (r:=r) (s:=s)
      f g a (.nil i) w htail
    refine (congrArg (twist ((r+s)*(p₀-1))) ?_).trans H.symm
    exact frontMulInitialCut (k:=k) (L:=L) (r:=r) (s:=s) f g a w e rfl em e'

#print axioms audit_general_cup_front_empty_cut
#print axioms audit_general_walk_cup_front
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
