import HigherReconstruction.GRFinal

/-!
# An honest unital associative k-algebra on a supplied vector space
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {V Z : Type u} [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

structure Bilin (k V : Type u) [Field k] [AddCommGroup V] [Module k V] where
  one : V
  mul : V →ₗ[k] V →ₗ[k] V
  left : ∀ x, mul one x = x
  right : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

structure Carrier (k : Type u) [Field k] where
  T : Type u
  [ring : Ring T]
  [alg : Algebra k T]

attribute [instance] Carrier.ring Carrier.alg

namespace Bilin
variable (R : Bilin k V)

def ring : Ring V where
  toAddCommGroup := inferInstance
  one := R.one
  mul := fun x y => R.mul x y
  mul_assoc := R.assoc
  one_mul := R.left
  mul_one := R.right
  zero_mul x := map_zero (R.mul.flip x)
  mul_zero x := map_zero (R.mul x)
  left_distrib x y z := map_add (R.mul x) y z
  right_distrib x y z := map_add (R.mul.flip z) x y

def alg : letI := R.ring; Algebra k V := by
  letI := R.ring
  exact Algebra.ofModule
    (fun c x y => map_smul (R.mul.flip y) c x)
    (fun c x y => map_smul (R.mul x) c y)

def carrier : Carrier k where
  T := V
  ring := R.ring
  alg := R.alg

variable (S : Bilin k Z)
def equiv (E : V ≃ₗ[k] Z) (hm : ∀ x y, E (R.mul x y) = S.mul (E x) (E y)) :
    R.carrier.T ≃ₐ[k] S.carrier.T := by
  have h1 : E R.one = S.one := by
    obtain ⟨x,hx⟩ := E.surjective S.one
    exact (S.right _).symm.trans (by rw [←hx,←hm,R.left])
  exact {
    toEquiv := E.toEquiv
    map_mul' := hm
    map_add' := map_add E
    commutes' := by
      intro a
      change E (a • R.one) = a • S.one
      rw [map_smul,h1] }

#print axioms carrier
#print axioms equiv
end Bilin
end HigherReconstruction.PCDual.GZ.Jacobi
