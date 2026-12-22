import HigherReconstruction.DiagonalTensorActions

/-!
# Compatibility of the opposite Koszul sign and operator composition
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue
section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem sign_homogeneous {x : Ops R V} {p : ℤ} (hx : parity x = twist p x) (q : ℤ) :
    signOp q x = twist (q*p) x := by
  rw [sign_apply,hx]
  unfold twist
  rw [Int.mul_emod]
  by_cases h : q%2=0
  · simp [h]
  · rw [if_neg h,show q%2=1 by omega,one_mul,Int.emod_emod]

theorem offset_signs (a b : ℤ) (x y f : Ops R V) :
    twist a x * (f * twist b y) = twist (a+b) (x*(f*y)) := by
  rw [twist_sum]
  unfold twist
  split <;> split <;> apply LinearMap.ext <;> intro z <;>
    simp only [LinearMap.neg_apply,Module.End.mul_apply,map_neg]

theorem compose_raw {r s q : ℤ} (x y a c f : Ops R V)
    (ha : parity a = twist r a) (hc : parity c = twist s c) (t : ℤ) :
    x * (signOp q (a * (signOp t f * c)) * y) =
    twist (q*(r+s)) ((x*a)*(signOp (t+q) f * (c*y))) := by
  rw [sign_mul,sign_mul,sign_homogeneous ha,sign_homogeneous hc,sign_sign,
    add_comm q t,offset_signs,mul_add]
  unfold twist
  split <;> apply LinearMap.ext <;> intro z <;>
    simp only [LinearMap.neg_apply,Module.End.mul_apply,map_neg]

end
#print axioms sign_homogeneous
#print axioms compose_raw
end
end HigherReconstruction.DiagonalOrdinary
