import HigherReconstruction.HHBarCharDGCornerBare

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

open DiagonalRight
namespace Idem.Link
variable {P Q : Idem B} (E : Link P Q)

/-- Signed conjugation in the ambient dg algebra; the sign is forced
by differentiating the left matrix unit of degree a. -/
def signed (i : ℤ) : Q.c.X i →ₗ[k] P.c.X i :=
  twist (E.a*i) (E.bare i)

theorem signed_apply (x : Q.c.X i) :
    E.signed i x = twist (E.a*i) (E.bare i x) :=
  DiagonalDual.twist_apply _ _ _

theorem signed_inverse (x : Q.c.X i) :
    E.symm.signed i (E.signed i x) = x := by
  rw [E.symm.signed_apply,E.signed_apply,twist_map,E.recover,← twist_sum,← add_mul]
  change twist ((E.b+E.a)*i) x=x
  rw [add_comm E.b E.a,E.e,zero_mul]
  rfl

def bij (i : ℤ) : Q.c.X i ≃ₗ[k] P.c.X i :=
  LinearEquiv.ofLinear (E.signed i) (E.symm.signed i)
    (LinearMap.ext (fun _ => E.symm.signed_inverse _))
    (LinearMap.ext (fun _ => E.signed_inverse _))

theorem bij_apply (x : Q.c.X i) :
    E.bij i x = twist (E.a*i) (E.bare i x) := E.signed_apply x

theorem signed_mul (e : i+j=n) (x : Q.c.X i) (y : Q.c.X j) :
    E.bij n (Q.algebra.m e x y) = P.algebra.m e (E.bij i x) (E.bij j y) := by
  subst n
  rw [E.bij_apply,E.bij_apply,E.bij_apply,E.bare_mul,mul_add,twist_sum,
      twist_map,twist_map,DiagonalDual.twist_apply,← twist_sum,← twist_sum,add_comm (E.a*i) (E.a*j)]

def conjugation : Iso Q.algebra P.algebra where
  eq := E.bij
  one := by
    refine (E.bij_apply (i:=0) Q.algebra.u).trans ?_
    rw [E.bare_one,mul_zero]; rfl
  mul := E.signed_mul
  d n x := by
    change P.c.d n (E.bij n x) = E.bij (n+1) (Q.c.d n x)
    rw [E.bij_apply,E.bij_apply,twist_map,E.bare_d,mul_add,mul_one,twist_sum]

#print axioms conjugation
#print axioms signed_inverse
end Idem.Link


end HigherReconstruction.Characteristic.Corner
