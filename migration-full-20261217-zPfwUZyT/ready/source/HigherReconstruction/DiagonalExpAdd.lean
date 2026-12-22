import HigherReconstruction.DiagonalExpRectangle

/-! # Addition for commuting nilpotent endomorphisms -/
noncomputable section
namespace HigherReconstruction.Characteristic.FlowExp
open Finset
variable {k U V W : Type*} [Field k] [CharZero k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (P : Module.End k U) (Q : Module.End k V) (D : Module.End k W)
    (f : U →ₗ[k] V →ₗ[k] W)
    (u : U) (v : V) (w : W) (t : k)

def left (P : Module.End k U) : Module.End k (Module.End k U) where
  toFun x := P.comp x
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

omit [CharZero k] in
theorem left_iter (n : ℕ) :
    ((⇑(left P))^[n] LinearMap.id) u = (⇑P)^[n] u := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (f:=⇑P)]
    exact congrArg P h

omit [CharZero k] in
theorem left_sum (N : ℕ) :
    Exp (left P) LinearMap.id t N u = Exp P u t N := by
  simp only [Exp,term,LinearMap.sum_apply,LinearMap.smul_apply,left_iter]

variable {P} {R : Module.End k U} {N : ℕ}

omit [CharZero k] in
theorem left_leibniz (h : Function.Commute R P) :
    Leibniz (left P) R (P+R) (LinearMap.id : Module.End k (Module.End k U)) LinearMap.id u := by
  intro i j
  change P (((⇑(left P))^[i] LinearMap.id) ((⇑R)^[j] u)) +
      R (((⇑(left P))^[i] LinearMap.id) ((⇑R)^[j] u)) =
      P (((⇑(left P))^[i] LinearMap.id) ((⇑R)^[j] u)) +
        ((⇑(left P))^[i] LinearMap.id) (R ((⇑R)^[j] u))
  rw [left_iter,left_iter,h.iterate_right i ((⇑R)^[j] u)]

theorem exp_add (h : Function.Commute R P) (hx : ∀ x, Stops P x N)
    (hy : Stops R u N) (hz : Stops (P+R) u N) :
    Exp (P+R) u t N = Exp P (Exp R u t N) t N := by
  have l : Stops (left P) (LinearMap.id : Module.End k U) N := by
    intro n hn
    exact LinearMap.ext fun x => (left_iter P x n).trans (hx x n hn)
  have e := exp_mul t (left_leibniz u h) l hy hz
  exact e.trans (left_sum P _ t N)

#print axioms left_iter
#print axioms left_leibniz
#print axioms exp_add
end HigherReconstruction.Characteristic.FlowExp
end
