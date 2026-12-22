import HigherReconstruction.HRMarkedGeneralCupSlots

/-!
# Every split after a designated slot is linear in that slot

The running prefix contains the same marked arrow throughout. One
actual marked cut is handled by the preceding prefix-slot theorem;
the recursion moves a fixed arrow from the remaining suffix, then
uses the literal equality of concatenated walks.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {j r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200

theorem audit_cup_scan_cons_exact (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X j) (w : Walk L x d)
    (h : v.deg+(j-1+w.deg)+(r+s)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) h =
      auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) h +
        auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.cons a (.nil _))) w
          (n:=n) (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

theorem audit_cup_slot_append_assoc (v : Walk L y z) (u : Walk L d y) (w : Walk L x d) :
    (v.append u).append w = v.append (u.append w) := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,append_cons,append_cons,ih]

private theorem cupSlotScanPrefixCongr (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x y) {v v' : Walk L y z} {h : v.deg+w.deg+(r+s)=n}
    {h' : v'.deg+w.deg+(r+s)=n} (e : v=v') :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v' w h' := by
  subst v'
  rfl

theorem audit_cup_scan_prefix_slot (f : TermsAt L r) (g : TermsAt L s) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L m d) (w : Walk L x m)
    (h : (v.deg+(j-1+u.deg))+w.deg+(r+s)=n) :
    ∃ e : (L.hom d y).X j →ₗ[k] (L.hom x z).X n, ∀ a,
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.cons a u)) w
        (n:=n) (by rw [deg_append,deg_cons]; exact h) = e a := by
  induction w with
  | nil =>
    exact audit_cup_piece_prefix_slot (k:=k) (L:=L) (j:=j) (r:=r) (s:=s)
      f g hf v u (.nil _) h
  | @cons i m' j₀ b w ih =>
    have htail : (v.deg+(j-1+(u.append (.cons (y:=i) (z:=m') b (.nil i))).deg))+
        w.deg+(r+s)=n := by
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    obtain ⟨A,HA⟩ := audit_cup_piece_prefix_slot (k:=k) (L:=L) (j:=j) (r:=r) (s:=s)
      f g hf v u (.cons b w) h
    obtain ⟨C,HC⟩ := ih (u.append (.cons (y:=i) (z:=m') b (.nil i))) htail
    refine ⟨A+C,?_⟩
    intro a
    let cut := Walk.cons (y:=i) (z:=m') b (.nil i)
    have ep : (v.append (.cons a u)).append cut =
        v.append (.cons a (u.append cut)) :=
      audit_cup_slot_append_assoc v (.cons a u) cut
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s),HA a]
    have en' : (v.append (.cons a (u.append cut))).deg+w.deg+(r+s)=n := by
      rw [deg_append,deg_cons]
      exact htail
    have en : ((v.append (.cons a u)).append cut).deg+w.deg+(r+s)=n :=
      (congrArg (fun t : Walk L i z => t.deg+w.deg+(r+s)) ep).trans en'
    change A a + auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g
      ((v.append (.cons a u)).append cut) w en = A a + C a
    apply congrArg (A a + ·)
    exact (cupSlotScanPrefixCongr (k:=k) (L:=L) (r:=r) (s:=s) f g w
      (h:=en) (h':=en') ep).trans (HC a)

#print axioms audit_cup_scan_cons_exact
#print axioms audit_cup_slot_append_assoc
#print axioms audit_cup_scan_prefix_slot
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
