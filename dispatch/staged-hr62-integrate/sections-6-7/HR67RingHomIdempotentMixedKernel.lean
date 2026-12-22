import Mathlib.RingTheory.Ideal.Maps

/-! The elementary mixed-product test for an idempotent read by a
RingHom into a commutative ring. No quotient or End carrier is unfolded. -/
namespace HigherReconstruction.FiniteQuotient.Recognition

private theorem ringHom_idempotentComplement_mul_eq_zero {B C : Type*}
    [Ring B] [Ring C] (f : B →+* C) (v : B) (hv : v * v = v) :
    f (1 - v) * f v = 0 := by
  have hm : f v * f v = f v :=
    (map_mul f v v).symm.trans (congrArg f hv)
  rw [map_sub f,map_one f,sub_mul,one_mul,hm,sub_self]

private theorem ringHom_three_mem_ker_of_outer_mul_eq_zero {B C : Type*}
    [Ring B] [CommRing C] (f : B →+* C) (l z r : B)
    (hz : f l * f r = 0) : l * z * r ∈ RingHom.ker f := by
  apply RingHom.mem_ker.mpr
  calc
    _ = f (l * z) * f r := map_mul f (l * z) r
    _ = (f l * f z) * f r := congrArg (fun c : C => c * f r) (map_mul f l z)
    _ = (f l * f r) * f z := mul_right_comm (f l) (f z) (f r)
    _ = 0 * f z := congrArg (fun c : C => c * f z) hz
    _ = 0 := zero_mul (f z)

theorem ringHom_idempotent_mixedLeft_mem_ker {B C : Type*}
    [Ring B] [CommRing C] (f : B →+* C) (v z : B) (hv : v * v = v) :
    (1 - v) * z * v ∈ RingHom.ker f :=
  ringHom_three_mem_ker_of_outer_mul_eq_zero f (1 - v) z v
    (ringHom_idempotentComplement_mul_eq_zero f v hv)

theorem ringHom_idempotent_mixedRight_mem_ker {B C : Type*}
    [Ring B] [CommRing C] (f : B →+* C) (v z : B) (hv : v * v = v) :
    v * z * (1 - v) ∈ RingHom.ker f :=
  ringHom_three_mem_ker_of_outer_mul_eq_zero f v z (1 - v)
    ((mul_comm (f v) (f (1 - v))).trans (ringHom_idempotentComplement_mul_eq_zero f v hv))

#print axioms ringHom_idempotent_mixedLeft_mem_ker
#print axioms ringHom_idempotent_mixedRight_mem_ker
end HigherReconstruction.FiniteQuotient.Recognition
