import HigherReconstruction.HHBarCharPolar

/-! The corner having no occupied omitted letter.  Neither finite
rank nor a choice of ordered exterior basis enters the inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Car
open CompletedDiagonalOperators
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {c a b x y : Ops R V}


structure Pair (c a : Ops R V) : Prop where
  cOdd : parity c = -c
  aOdd : parity a = -a
  cc : c*c = 0
  aa : a*a = 0
  law : c*a + a*c = 1

def Corner (c a x : Ops R V) : Prop := c*x = 0 ∧ x*a = 0
def Fixed (c a x : Ops R V) : Prop := delta c x = 0 ∧ delta a x = 0

def extend (c a x : Ops R V) := x + a * parity x * c

namespace Pair
variable (P : Pair c a)
include P

theorem pc : c*a*c = c := by
  have e := congrArg (· * c) P.law
  simpa only [add_mul,mul_assoc,P.cc,mul_zero,add_zero,one_mul] using e

theorem ap : a*(c*a) = a := by
  have e := congrArg (a * ·) P.law
  dsimp only at e
  rw [mul_add,← mul_assoc a a,P.aa,zero_mul,add_zero,mul_one] at e
  exact e

theorem even : parity (c*a) = c*a := by
  rw [map_mul,P.cOdd,P.aOdd,Point.negmul,Point.mulneg,neg_neg]

theorem corners (hx : Corner c a x) : c*a*x = x ∧ x*(c*a) = x := by
  have l := congrArg (· * x) P.law
  have r := congrArg (x * ·) P.law
  dsimp only at l r
  rw [add_mul,mul_assoc a c,hx.1,mul_zero,add_zero,one_mul] at l
  rw [mul_add,← mul_assoc x a,hx.2,zero_mul,add_zero,mul_one] at r
  exact ⟨l,r⟩

theorem twistCorner (hx : Corner c a x) : Corner c a (parity x) := by
  have l := congrArg parity hx.1
  have r := congrArg parity hx.2
  rw [map_mul,P.cOdd,Point.negmul,map_zero,neg_eq_zero] at l
  rw [map_mul,P.aOdd,Point.mulneg,map_zero,neg_eq_zero] at r
  exact ⟨l,r⟩

theorem fixed_eq (hx : Fixed c a x) : c*a*x = x*(c*a) := by
  have l := hx.2
  have r := flip P.cOdd hx.1
  rw [delta_apply,sub_eq_zero] at l
  rw [delta_apply,parity_twice,sub_eq_zero] at r
  rw [mul_assoc,l,← mul_assoc,r,mul_assoc]

theorem project (hx : Fixed c a x) : Corner c a (c*a*x) := by
  constructor
  · rw [← mul_assoc,← mul_assoc,P.cc,zero_mul,zero_mul]
  · rw [P.fixed_eq hx,mul_assoc,mul_assoc,P.aa,mul_zero,mul_zero]

theorem extension (hx : Corner c a x) : Fixed c a (extend c a x) := by
  have t := P.twistCorner hx
  have e : parity (extend c a x) = parity x + a * x * c := by
    rw [extend,map_add,map_mul,map_mul,parity_twice,P.aOdd,P.cOdd,Point.negmul,Point.negmul,
      Point.mulneg,neg_neg]
  constructor
  · rw [delta_apply,e,extend,mul_add,hx.1,zero_add,← mul_assoc c,← mul_assoc,(P.corners t).1,
      add_mul,mul_assoc _ c c,P.cc,mul_zero,add_zero,sub_self]
  · rw [delta_apply,e,extend,mul_add,← mul_assoc a,← mul_assoc,P.aa,zero_mul,zero_mul,add_zero,
      add_mul,t.2,zero_add,mul_assoc _ c a,mul_assoc,(P.corners hx).2,sub_self]

theorem project_extension (hx : Corner c a x) : c*a*extend c a x = x := by
  rw [extend,mul_add,(P.corners hx).1,← mul_assoc (c*a),← mul_assoc,
    mul_assoc c a a,P.aa,mul_zero,zero_mul,zero_mul,add_zero]

theorem restore (hx : Fixed c a x) : extend c a (c*a*x) = x := by
  have h := hx.1
  rw [delta_apply,sub_eq_zero] at h
  rw [extend,map_mul,P.even,← mul_assoc a,P.ap,mul_assoc a,← h,← mul_assoc a c,
    ← add_mul,P.law,one_mul]

theorem product (hx : Fixed c a x) (y : Ops R V) :
    c*a*x * (c*a*y) = c*a*(x*y) := by
  have cp := (P.corners (P.project hx)).2
  rw [← mul_assoc (c*a*x),cp,mul_assoc]

#print axioms restore
#print axioms extension
#print axioms product
end Pair
end HigherReconstruction.Characteristic.K.Car
