import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# A marked slot in either factor of the genuine multi-object cup cut

The split is on the original composable Walk, with its endpoint
objects and degrees fixed. If a designated input is in the first
factor, use that factor's actual multilinear slot and right-multiply
by the fixed second value. If it is in the second, do the other
order. This is the split-level linearity step, not yet a proof of
the general graph cup differential or cycle closure.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {j r s n : ℤ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

private def cupTwistLinear {M : Type*} [AddCommGroup M] [Module k M] (p : ℤ) : M →ₗ[k] M :=
  if p%2 = 0 then LinearMap.id else -LinearMap.id

private theorem cupTwistLinear_apply {M : Type*} [AddCommGroup M] [Module k M] (p : ℤ) (x : M) :
    cupTwistLinear (k:=k) p x = twist p x := by
  unfold cupTwistLinear twist
  split <;> rfl

private theorem cupPieceAs (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j' : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j') (ec : i+j'=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j'
  rfl

theorem audit_cup_piece_prefix_slot (f : TermsAt L r) (g : TermsAt L s)
    (hf : Multilinear f) (v : Walk L y z) (u : Walk L m d) (w : Walk L x m)
    (h : (v.deg+(j-1+u.deg))+w.deg+(r+s)=n) :
    ∃ e : (L.hom d y).X j →ₗ[k] (L.hom x z).X n, ∀ a,
      auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g (v.append (.cons a u)) w
        (n:=n) (by rw [deg_append,deg_cons]; exact h) = e a := by
  let i := v.deg+(j-1+u.deg)+r
  have hm : i+(w.deg+s)=n := by dsimp [i]; omega
  obtain ⟨φ,Hφ⟩ := hf (p:=j) (n:=i) v u rfl
  refine ⟨(cupTwistLinear (k:=k) (s*(v.deg+(j-1+u.deg)))).comp
    (((L.m hm).flip (g w rfl)).comp φ),?_⟩
  intro a
  have ed : (v.append (.cons a u)).deg = v.deg+(j-1+u.deg) := by
    rw [deg_append,deg_cons]
  have ha : f (v.append (.cons a u)) (n:=i) (congrArg (·+r) ed) = φ a := Hφ a
  refine (cupPieceAs (k:=k) (L:=L) (r:=r) (s:=s) (n:=n) f g (v.append (.cons a u)) w (congrArg (·+r) ed) rfl hm
    (by rw [deg_append,deg_cons]; exact h)).trans ?_
  change twist (s*(v.append (.cons a u)).deg)
      (L.m hm (f (v.append (.cons a u)) (congrArg (·+r) ed)) (g w rfl)) =
    cupTwistLinear (k:=k) (s*(v.deg+(j-1+u.deg))) (L.m hm (φ a) (g w rfl))
  rw [cupTwistLinear_apply]
  exact congrArg₂ twist (congrArg (s*·) ed)
    (congrArg (fun t => L.m hm t (g w rfl)) ha)

theorem audit_cup_piece_suffix_slot (f : TermsAt L r) (g : TermsAt L s)
    (hg : Multilinear g) (v : Walk L m z) (u : Walk L y m) (w : Walk L x d)
    (h : v.deg+(u.deg+(j-1+w.deg))+(r+s)=n) :
    ∃ e : (L.hom d y).X j →ₗ[k] (L.hom x z).X n, ∀ a,
      auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (u.append (.cons a w))
        (n:=n) (by rw [deg_append,deg_cons]; exact h) = e a := by
  let i := u.deg+(j-1+w.deg)+s
  have hm : (v.deg+r)+i=n := by dsimp [i]; omega
  obtain ⟨φ,Hφ⟩ := hg (p:=j) (n:=i) u w rfl
  refine ⟨(cupTwistLinear (k:=k) (s*v.deg)).comp ((L.m hm (f v rfl)).comp φ),?_⟩
  intro a
  have ed : (u.append (.cons a w)).deg = u.deg+(j-1+w.deg) := by
    rw [deg_append,deg_cons]
  have ha : g (u.append (.cons a w)) (n:=i) (congrArg (·+s) ed) = φ a := Hφ a
  refine (cupPieceAs (k:=k) (L:=L) (r:=r) (s:=s) (n:=n) f g v (u.append (.cons a w)) rfl (congrArg (·+s) ed) hm
    (by rw [deg_append,deg_cons]; exact h)).trans ?_
  change twist (s*v.deg) (L.m hm (f v rfl)
      (g (u.append (.cons a w)) (congrArg (·+s) ed))) =
    cupTwistLinear (k:=k) (s*v.deg) (L.m hm (f v rfl) (φ a))
  rw [cupTwistLinear_apply]
  exact congrArg (fun t => twist (s*v.deg) (L.m hm (f v rfl) t)) ha

#print axioms audit_cup_piece_prefix_slot
#print axioms audit_cup_piece_suffix_slot
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
