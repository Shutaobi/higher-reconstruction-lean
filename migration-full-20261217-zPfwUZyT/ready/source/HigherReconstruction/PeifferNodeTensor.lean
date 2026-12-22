import HigherReconstruction.PeifferNodeQuotient
import HigherReconstruction.PeifferNodeSplit
import HigherReconstruction.PeifferNodeAxes

/-! # Actual skew coordinates on Λe, eΛ and eΛe -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]

include k in
theorem double_cancel {x y : Λ} (h : x+x=y+y) : x=y := by
  apply sub_eq_zero.mp
  apply cancel_two k
  calc
    _ = x+x-(y+y) := by abel
    _ = 0 := by rw [h,sub_self]

theorem z_e : Y.z * W.e = W.e := by
  apply double_cancel (k:=k)
  rw [← mul_add,← Y.average,mul_add,Y.sq,mul_one,add_comm]

theorem e_z : W.e * Y.z = W.e := by
  apply double_cancel (k:=k)
  rw [← add_mul,← Y.average,add_mul,Y.sq,one_mul,add_comm]

def linL : S →ₗ[k] W.L where
  toFun x := W.cutL (Y.j x)
  map_add' x y := Subtype.ext (by
    change Y.j (x+y)*W.e = Y.j x*W.e + Y.j y*W.e
    rw [map_add,add_mul])
  map_smul' c x := Subtype.ext (by
    change Y.j (c • x)*W.e = c • (Y.j x*W.e)
    rw [map_smul,smul_mul_assoc])

def linR : S →ₗ[k] W.R where
  toFun x := W.cutR (Y.j x)
  map_add' x y := Subtype.ext (by
    change W.e*Y.j (x+y) = W.e*Y.j x + W.e*Y.j y
    rw [map_add,mul_add])
  map_smul' c x := Subtype.ext (by
    change W.e*Y.j (c • x) = c • (W.e*Y.j x)
    rw [map_smul,mul_smul_comm])

omit [NeZero (2:k)] in
theorem left_pair (x : S) : (Y.linL x).val + (Y.linL x).val = Y.pair (x,x) := by
  change Y.j x*W.e + Y.j x*W.e = _
  rw [← mul_add,← Y.average,mul_add,mul_one,Y.pure,add_comm]

omit [NeZero (2:k)] in
theorem right_pair (x : S) : (Y.linR x).val + (Y.linR x).val = Y.pair (x,r.σ x) := by
  change W.e*Y.j x + W.e*Y.j x = _
  rw [← add_mul,← Y.average,add_mul,one_mul,Y.twist,Y.pure,add_comm]

theorem bijL : Function.Bijective Y.linL := by
  constructor
  · intro x y h
    have e : Y.pair (x,x) = Y.pair (y,y) := by rw [←Y.left_pair,←Y.left_pair,h]
    exact congrArg Prod.fst (Y.pair.injective e)
  · rintro ⟨l,hl⟩
    change l*W.e=l at hl
    obtain ⟨⟨x,y⟩,rfl⟩ := Y.pair.surjective l
    refine ⟨x+y,Subtype.ext ?_⟩
    change Y.j (x+y)*W.e = Y.pair (x,y)
    apply Eq.trans _ hl
    rw [Y.pure,map_add,add_mul,add_mul,mul_assoc,Y.z_e]

theorem bijR : Function.Bijective Y.linR := by
  constructor
  · intro x y h
    have e : Y.pair (x,r.σ x) = Y.pair (y,r.σ y) := by rw [←Y.right_pair,←Y.right_pair,h]
    exact congrArg Prod.fst (Y.pair.injective e)
  · rintro ⟨l,hl⟩
    change W.e*l=l at hl
    obtain ⟨⟨x,y⟩,rfl⟩ := Y.pair.surjective l
    refine ⟨x+r.σ y,Subtype.ext ?_⟩
    change W.e*Y.j (x+r.σ y) = Y.pair (x,y)
    apply Eq.trans _ hl
    have e := Y.twist (r.σ y)
    rw [r.involutive] at e
    rw [Y.pure,map_add,mul_add,mul_add,←e,←mul_assoc,Y.e_z]

theorem corner (c : W.C) : ∃ x : r.base, c.val = Y.j x.val*W.e ∧ c.val = W.e*Y.j x.val := by
  obtain ⟨x,hx⟩ := Y.bijL.2 ⟨c.val,c.property.1⟩
  obtain ⟨y,hy⟩ := Y.bijR.2 ⟨c.val,c.property.2⟩
  have e : Y.pair (x,x) = Y.pair (y,r.σ y) := by rw [←Y.left_pair,←Y.right_pair,hx,hy]
  have g := Y.pair.injective e
  obtain rfl : x = y := congrArg Prod.fst g
  exact ⟨⟨x,(congrArg Prod.snd g).symm⟩,(congrArg Subtype.val hx).symm,(congrArg Subtype.val hy).symm⟩

theorem commute (x : r.base) : W.e*Y.j x.val = Y.j x.val*W.e := by
  apply double_cancel (k:=k)
  change (Y.linR x.val).val+(Y.linR x.val).val=(Y.linL x.val).val+(Y.linL x.val).val
  rw [Y.right_pair,Y.left_pair,r.fixed]

def mid (x : r.base) : W.C :=
  ⟨Y.j x.val*W.e,by
    constructor
    · change Y.j x.val*W.e*W.e=_
      rw [mul_assoc,W.he]
    · change W.e*(Y.j x.val*W.e)=_
      rw [←mul_assoc,Y.commute,mul_assoc,W.he]⟩

theorem lc (x : S) (c : W.C) (a : r.base) (h : c.val = Y.j a.val*W.e) :
    W.LC (Y.linL x) c = Y.linL (a.val*x) := by
  apply Subtype.ext
  change Y.j x*W.e*c.val=Y.j (a.val*x)*W.e
  rw [h,mul_assoc,←mul_assoc W.e,Y.commute,mul_assoc _ W.e W.e,W.he,
    ←mul_assoc,←map_mul,mul_comm x a.val]

theorem cr (y : S) (c : W.C) (a : r.base) (h : c.val = W.e*Y.j a.val) :
    W.CR c (Y.linR y) = Y.linR (a.val*y) := by
  apply Subtype.ext
  change c.val*(W.e*Y.j y)=W.e*Y.j (a.val*y)
  rw [h,←mul_assoc,Y.commute a,mul_assoc _ W.e W.e,W.he,
    ←Y.commute,mul_assoc,map_mul]

#print axioms corner
#print axioms bijL
#print axioms bijR
end Auslander
end HigherReconstruction.ResidueDual.Node
