import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Arbitrary cuts preserve linearity in the same actual marked slot

Scan up to the marked arrow through a fixed prefix, then use the
proved post-slot scan. Thus the literal cup preserves multilinearity
over any Table, with no assumption of a Frame, a chosen panel, or a
global comparison. Differential compatibility is separate.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {j r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200

theorem audit_cup_scan_suffix_slot (f : TermsAt L r) (g : TermsAt L s)
    (hf : Multilinear f) (hg : Multilinear g)
    (v : Walk L m z) (u : Walk L y m) (w : Walk L x d)
    (h : v.deg+(u.deg+(j-1+w.deg))+(r+s)=n) :
    ∃ e : (L.hom d y).X j →ₗ[k] (L.hom x z).X n, ∀ a,
      auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (u.append (.cons a w))
        (n:=n) (by rw [deg_append,deg_cons]; exact h) = e a := by
  induction u with
  | nil =>
    have h₀ : v.deg+(j-1+w.deg)+(r+s)=n := by simpa only [deg_nil,zero_add] using h
    have h₁ : (v.deg+(j-1+(Walk.nil (L:=L) d).deg))+w.deg+(r+s)=n := by
      rw [deg_nil]
      omega
    obtain ⟨A,HA⟩ := audit_cup_piece_suffix_slot (k:=k) (L:=L) (j:=j) (r:=r) (s:=s)
      f g hg v (.nil _) w h
    obtain ⟨C,HC⟩ := audit_cup_scan_prefix_slot (k:=k) (L:=L) (j:=j) (r:=r) (s:=s)
      f g hf v (.nil d) w h₁
    refine ⟨A+C,?_⟩
    intro a
    change auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) h₀ = A a + C a
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s)]
    exact congrArg₂ (·+·) (HA a) (HC a)
  | @cons i m' j₀ b u ih =>
    let cut := Walk.cons (y:=i) (z:=m') b (.nil i)
    have h₁ : (v.append cut).deg+(u.deg+(j-1+w.deg))+(r+s)=n := by
      change (v.append (.cons b (.nil i))).deg+(u.deg+(j-1+w.deg))+(r+s)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    obtain ⟨A,HA⟩ := audit_cup_piece_suffix_slot (k:=k) (L:=L) (j:=j) (r:=r) (s:=s)
      f g hg v (.cons b u) w h
    obtain ⟨C,HC⟩ := ih (v.append cut) h₁
    refine ⟨A+C,?_⟩
    intro a
    have en : v.deg+(j₀-1+(u.append (.cons a w)).deg)+(r+s)=n := by
      rw [deg_append,deg_cons]
      rw [deg_cons] at h
      omega
    change auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v
      (.cons b (u.append (.cons a w))) en = A a + C a
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s)]
    exact congrArg₂ (·+·) (HA a) (HC a)

theorem audit_general_walk_cup_linear (f : TermsAt L r) (g : TermsAt L s)
    (hf : Multilinear f) (hg : Multilinear g) :
    Multilinear (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) := by
  intro x y z d j n v u h
  have ht : (Walk.nil (L:=L) z).deg+(v.deg+(j-1+u.deg))+(r+s)=n := by
    rw [deg_nil,zero_add]
    exact h
  obtain ⟨G,HG⟩ := audit_cup_scan_suffix_slot (k:=k) (L:=L) (j:=j) (r:=r) (s:=s)
    f g hf hg (.nil z) v u ht
  exact ⟨G,fun a => HG a⟩

#print axioms audit_cup_scan_suffix_slot
#print axioms audit_general_walk_cup_linear
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
