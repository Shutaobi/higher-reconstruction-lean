import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# Literal empty and unary values of the actual multi-object H⁰ cup

In ordinary degree zero the cup has no cut sign. For a single arrow,
the two cuts multiply its two values by the appropriate endpoint
objects, not by a global unit. This proves the actual empty-word
closedness and the exact unary formula needed for the shared-end
differential cancellation.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {p n : ℤ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

private theorem cupZeroPiece (f g : TermsAt L 0) (v : Walk L y z) (w : Walk L x y)
    {i j : ℤ} (ea : v.deg+0=i) (eb : w.deg+0=j) (em : i+j=n)
    (h : v.deg+w.deg+(0+0)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=0) (s:=0) f g v w h =
      L.m em (f v ea) (g w eb) := by
  subst i
  subst j
  change twist (0*v.deg) (L.m em (f v rfl) (g w rfl)) = _
  simp only [zero_mul,twist,Int.zero_emod,if_true]

theorem audit_general_hzero_cup_head (f g : TermsAt L 0) (x : S) :
    head (auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g) x =
      L.m (zero_add 0) (head f x) (head g x) :=
  cupZeroPiece (k:=k) (L:=L) (n:=0) f g (.nil x) (.nil x) rfl rfl rfl rfl

theorem audit_general_hzero_cup_one_value (f g : TermsAt L 0) (a : (L.hom x y).X p)
    (_en : p-1=n) (e : (Walk.cons a (.nil x)).deg+0=n) :
    auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g (Walk.cons a (.nil x)) (n:=n) e =
      L.m (zero_add n) (head f y) (g (Walk.cons a (.nil x)) e) +
        L.m (add_zero n) (f (Walk.cons a (.nil x)) e) (head g x) := by
  have hh₁ : (Walk.nil (L:=L) y).deg+(Walk.cons a (.nil x)).deg+(0+0)=n := by
    rw [deg_nil,deg_cons,deg_nil]
    omega
  have hh₂ : (Walk.cons a (.nil x)).deg+(Walk.nil (L:=L) x).deg+(0+0)=n := by
    rw [deg_nil,deg_cons,deg_nil]
    omega
  change auditCupPiece (k:=k) (L:=L) (r:=0) (s:=0) f g (.nil y) (.cons a (.nil x)) hh₁ +
    auditCupPiece (k:=k) (L:=L) (r:=0) (s:=0) f g (.cons a (.nil x)) (.nil x) hh₂ = _
  exact congrArg₂ (·+·)
    (cupZeroPiece (k:=k) (L:=L) f g (.nil y) (.cons a (.nil x)) rfl e (zero_add n) hh₁)
    (cupZeroPiece (k:=k) (L:=L) f g (.cons a (.nil x)) (.nil x) e rfl (add_zero n) hh₂)

theorem audit_general_hzero_cup_empty_closed {f g : TermsAt L 0}
    (hf : Closed f) (hg : Closed g) (x : S) :
    (L.hom x x).d 0 (head (auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g) x) =
      rhs (auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g) (.nil x) (n:=1) rfl := by
  rw [audit_general_hzero_cup_head (k:=k) (L:=L) f g x]
  have h := L.leibniz (zero_add (0 : ℤ)) (head f x) (head g x)
  rw [empty_closed hf x,empty_closed hg x,map_zero,LinearMap.zero_apply,
    map_zero,DiagonalEnriched.twist_zero,zero_add] at h
  exact h.trans (rhs_empty _ _).symm

#print axioms audit_general_hzero_cup_head
#print axioms audit_general_hzero_cup_one_value
#print axioms audit_general_hzero_cup_empty_closed
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
