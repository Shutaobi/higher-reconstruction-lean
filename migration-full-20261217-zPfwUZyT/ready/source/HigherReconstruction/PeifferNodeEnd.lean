import HigherReconstruction.PeifferNodeSplit
import HigherReconstruction.PeifferNodeAxes

/-! # Auslander in this example, directly
Let F be any R-linear endomorphism of S. On the anti-invariants x
we have aF(x)=xF(a), because a²x=(ax)a. Taking x=b forces a | F(a)
by the second parameter modulo the first. Thus F is multiplication
by a single scalar on each summand, and a unique skew operator on S.
This needs neither a general invariant theorem nor finite jets.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

theorem even_product {x y : S} (h : r.σ x = -x) (g : r.σ y = -y) :
    r.σ (x*y) = x*y := by rw [map_mul,h,g,neg_mul_neg]

theorem linear_even (F : Module.End r.base S) (x y : S) (h : r.σ x = x) :
    F (x*y) = x * F y := F.map_smul (⟨x,h⟩ : r.base) y

theorem linear_fixed (F : Module.End r.base S) (x : S) (h : r.σ x = x) :
    F x = x * F 1 := by simpa only [mul_one] using r.linear_even F x 1 h

variable {r} (P : r.Axes)
include P

theorem anti_cross (F : Module.End r.base S) (x : S) (h : r.σ x = -x) :
    r.a * F x = x * F r.a := by
  apply P.inj
  change r.a*(r.a*F x) = r.a*(x*F r.a)
  rw [← mul_assoc,← mul_assoc,← r.linear_even F _ _ (r.even_product r.neg_a r.neg_a),
    ← r.linear_even F _ _ (r.even_product r.neg_a h),mul_assoc,mul_assoc,mul_comm r.a x]

theorem anti_scalar (F : Module.End r.base S) :
    ∃ t : S, ∀ x, r.σ x = -x → F x = x*t := by
  obtain ⟨t,ht⟩ := P.regular _ _ (anti_cross P F _ r.neg_b)
  refine ⟨t,fun x hx => P.inj ?_⟩
  change r.a*F x = r.a*(x*t)
  rw [anti_cross P F x hx,ht,mul_left_comm]

variable [NeZero (2:k)]
theorem skew_unique (x y v w : S) (h : ∀ c, x*c+y*r.σ c = v*c+w*r.σ c) :
    x=v ∧ y=w := by
  have e := h 1
  rw [map_one,mul_one,mul_one,mul_one,mul_one] at e
  have f := h r.a
  rw [r.neg_a,mul_neg,mul_neg,← sub_eq_add_neg,← sub_eq_add_neg,← sub_mul,← sub_mul,
      mul_comm _ r.a,mul_comm (v-w) r.a] at f
  have g := P.inj f
  have a : x = v := by
    apply sub_eq_zero.mp
    apply cancel_two k
    calc
      _ = (x+y)+(x-y) - ((v+w)+(v-w)) := by abel
      _ = 0 := by rw [e,g,sub_self]
  exact ⟨a,add_left_cancel (a ▸ e : v+y=v+w)⟩

theorem skew_exists (F : Module.End r.base S) :
    ∃ x y, ∀ c, F c = x*c+y*r.σ c := by
  obtain ⟨t,ht⟩ := anti_scalar P F
  refine ⟨half k S*(F 1+t),half k S*(F 1-t),?_⟩
  intro c
  obtain ⟨⟨u,v⟩,rfl⟩ := r.split.surjective c
  rw [r.split_reflect,r.split_apply,map_add,r.linear_fixed F _ (r.fixed u),ht _ (r.skew v)]
  have e : half k S*(F 1+t)+half k S*(F 1-t) = F 1 := by
    rw [← mul_add,show F 1 + t + (F 1 - t) = F 1 + F 1 by abel,twice]
  have f : half k S*(F 1+t)-half k S*(F 1-t) = t := by
    rw [← mul_sub,show F 1 + t - (F 1 - t) = t + t by abel,twice]
  calc
    _ = (half k S*(F 1+t)+half k S*(F 1-t))*u.val +
          (half k S*(F 1+t)-half k S*(F 1-t))*v.val := by rw [e,f,mul_comm _ (F 1),mul_comm _ t]
    _ = _ := by rw [add_mul,sub_mul,mul_add _ u.val v.val,mul_sub _ u.val v.val]; abel

#print axioms anti_scalar
#print axioms skew_exists
#print axioms skew_unique
end Reflection
end HigherReconstruction.ResidueDual.Node
