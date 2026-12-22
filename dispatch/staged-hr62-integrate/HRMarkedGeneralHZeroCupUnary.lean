import HigherReconstruction.HRMarkedGeneralHZeroCupLow

/-!
# The actual unary differential of the multi-object H⁰ cup

At the sole internal split there is a single shared contribution
f₀(y) · a · g₀(x). Table associativity cancels the appearances with
opposite signs. This is genuine closure at one arrow with arbitrary
arrow degree, not the asserted all-arity cocycle law.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z t : S} {p : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

private theorem cupHZeroAssoc {p₁ p₂ p₃ i j n : ℤ}
    (e₁ : p₁+p₂=i) (e₂ : i+p₃=n) (e₃ : p₂+p₃=j) (e₄ : p₁+j=n)
    (a : (L.hom z t).X p₁) (b : (L.hom y z).X p₂) (c : (L.hom x y).X p₃) :
    L.m e₂ (L.m e₁ a b) c = L.m e₄ a (L.m e₃ b c) := by
  subst i
  subst j
  exact L.assoc rfl e₂ a b c

theorem audit_general_hzero_cup_unary_closed {f g : TermsAt L 0}
    (hf : Closed f) (hg : Closed g) (a : (L.hom x y).X (p+1))
    (ea : (Walk.cons a (.nil x)).deg+0=p) :
    (L.hom x y).d p (auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g
      (.cons a (.nil x)) (n:=p) ea) =
      rhs (auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g) (.cons a (.nil x))
        (n:=p+1) (congrArg (·+1) ea) := by
  let cup : TermsAt L 0 := fun {_ _ n} w e =>
    auditWalkCup (k:=k) (L:=L) (r:=0) (s:=0) f g w (n:=n) e
  let w₁ : Walk L x y := .cons a (.nil x)
  let da := (L.hom x y).d (p+1) a
  let wd : Walk L x y := .cons da (.nil x)
  have ed : wd.deg+0=p+1 := by
    change (Walk.cons da (.nil x)).deg+0=p+1
    rw [deg_cons,deg_nil]
    omega
  let fx := head f x
  let fy := head f y
  let gx := head g x
  let gy := head g y
  let fa := f w₁ (n:=p) ea
  let ga := g w₁ (n:=p) ea
  let fd := f wd (n:=p+1) ed
  let gd := g wd (n:=p+1) ed
  have sfy : (L.hom y y).d 0 fy = 0 := empty_closed hf y
  have sgx : (L.hom x x).d 0 gx = 0 := empty_closed hg x
  have dfa : (L.hom x y).d p fa =
      L.m (add_zero (p+1)) a fx - L.m (zero_add (p+1)) fy a - fd :=
    (hf w₁ ea).trans (rhs_one f a (by omega))
  have dga : (L.hom x y).d p ga =
      L.m (add_zero (p+1)) a gx - L.m (zero_add (p+1)) gy a - gd :=
    (hg w₁ ea).trans (rhs_one g a (by omega))
  have cf : cup w₁ (n:=p) ea = L.m (zero_add p) fy ga + L.m (add_zero p) fa gx :=
    audit_general_hzero_cup_one_value (k:=k) (L:=L) f g a (by omega) ea
  have cd : cup wd (n:=p+1) ed = L.m (zero_add (p+1)) fy gd +
      L.m (add_zero (p+1)) fd gx :=
    audit_general_hzero_cup_one_value (k:=k) (L:=L) f g da (by omega) ed
  have cuX : head cup x = L.m (zero_add 0) fx gx := audit_general_hzero_cup_head f g x
  have cuY : head cup y = L.m (zero_add 0) fy gy := audit_general_hzero_cup_head f g y
  have rC : rhs cup w₁ (n:=p+1) (congrArg (·+1) ea) =
      L.m (add_zero (p+1)) a (L.m (zero_add 0) fx gx) -
        L.m (zero_add (p+1)) (L.m (zero_add 0) fy gy) a -
          (L.m (zero_add (p+1)) fy gd + L.m (add_zero (p+1)) fd gx) := by
    calc
      _ = L.m (add_zero (p+1)) a (head cup x) -
            L.m (zero_add (p+1)) (head cup y) a - cup wd (n:=p+1) ed :=
        rhs_one cup a (by omega)
      _ = _ := by rw [cuX,cuY,cd]
  have d₁ : (L.hom x y).d p (L.m (zero_add p) fy ga) =
      L.m (zero_add (p+1)) fy ((L.hom x y).d p ga) := by
    have hh := L.leibniz (zero_add p) fy ga
    rw [sfy,map_zero,LinearMap.zero_apply,zero_add] at hh
    simpa only [twist,Int.zero_emod,if_true] using hh
  have d₂ : (L.hom x y).d p (L.m (add_zero p) fa gx) =
      L.m (add_zero (p+1)) ((L.hom x y).d p fa) gx := by
    have hh := L.leibniz (add_zero p) fa gx
    rw [sgx,map_zero,DiagonalEnriched.twist_zero,add_zero] at hh
    exact hh
  have mid : L.m (zero_add (p+1)) fy (L.m (add_zero (p+1)) a gx) =
      L.m (add_zero (p+1)) (L.m (zero_add (p+1)) fy a) gx :=
    (cupHZeroAssoc (L:=L) (zero_add (p+1)) (add_zero (p+1))
      (add_zero (p+1)) (zero_add (p+1)) fy a gx).symm
  have lft : L.m (zero_add (p+1)) fy (L.m (zero_add (p+1)) gy a) =
      L.m (zero_add (p+1)) (L.m (zero_add 0) fy gy) a :=
    (cupHZeroAssoc (L:=L) (zero_add 0) (zero_add (p+1))
      (zero_add (p+1)) (zero_add (p+1)) fy gy a).symm
  have rgt : L.m (add_zero (p+1)) (L.m (add_zero (p+1)) a fx) gx =
      L.m (add_zero (p+1)) a (L.m (zero_add 0) fx gx) :=
    cupHZeroAssoc (L:=L) (add_zero (p+1)) (add_zero (p+1))
      (zero_add 0) (add_zero (p+1)) a fx gx
  change (L.hom x y).d p (cup w₁ (n:=p) ea) = rhs cup w₁ (n:=p+1) (congrArg (·+1) ea)
  rw [cf,map_add,d₁,d₂,dfa,dga,rC]
  simp only [map_sub,LinearMap.sub_apply]
  rw [mid,lft,rgt]
  abel

#print axioms audit_general_hzero_cup_unary_closed
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
