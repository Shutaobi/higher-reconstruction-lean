import HigherReconstruction.PeifferNodeLinear

/-! # The two transverse first-order coordinates are linear over the fixed algebra via evaluation -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

variable [NeZero (2:k)]
variable {r} (P : r.Axes)
include P

theorem derivative_add (x y : S) :
    r.derivative (x+y) = r.derivative x + r.derivative y := by
  obtain ⟨c,u,v,h⟩ := r.decomp x
  obtain ⟨d,t,w,g⟩ := r.decomp y
  have e : x+y=(c+d : r.base).val + (r.a*(u+t : r.base).val+r.b*(v+w : r.base).val) := by
    change x+y= (c.val+d.val)+(r.a*(u.val+t.val)+r.b*(v.val+w.val))
    rw [h,g,mul_add,mul_add];abel
  rw [derivative_of P _ _ _ e,derivative_of P _ _ _ h,derivative_of P _ _ _ g]
  exact Prod.ext (map_add r.eval u.val t.val) (map_add r.eval v.val w.val)

theorem derivative_fixed (z : r.base) (x : S) :
    r.derivative (z.val*x) = (r.eval z.val * (r.derivative x).1,r.eval z.val * (r.derivative x).2) := by
  obtain ⟨c,u,v,h⟩ := r.decomp x
  have e : z.val*x=(z*c : r.base).val + (r.a*(z*u : r.base).val+r.b*(z*v : r.base).val) := by
    change z.val*x=z.val*c.val+(r.a*(z.val*u.val)+r.b*(z.val*v.val))
    rw [h,mul_add,mul_add,mul_left_comm _ r.a,mul_left_comm _ r.b]
  rw [derivative_of P _ _ _ e,derivative_of P _ _ _ h]
  exact Prod.ext (map_mul r.eval z.val u.val) (map_mul r.eval z.val v.val)

theorem derivative_smul (c : k) (x : S) :
    r.derivative (c • x) = c • r.derivative x := by
  let z : r.base := ⟨algebraMap k S c,r.σ.commutes c⟩
  change r.derivative (c • x) = (c • (r.derivative x).1,c • (r.derivative x).2)
  have e := derivative_fixed P z x
  change r.derivative (algebraMap k S c*x) =
    (r.eval (algebraMap k S c)*(r.derivative x).1,r.eval (algebraMap k S c)*(r.derivative x).2) at e
  rw [r.eval.commutes] at e
  simp only [Algebra.smul_def]
  exact e

def jet : S →ₗ[k] O k × O k where
  toFun := r.derivative
  map_add' := derivative_add P
  map_smul' := derivative_smul P

theorem jet_a : jet P r.a = (1,0) := by
  change r.derivative r.a = _
  rw [derivative_of P 0 1 0 (x:=r.a) (by
    change r.a=0+(r.a*1+r.b*0)
    rw [mul_one,mul_zero,add_zero,zero_add])]
  exact Prod.ext (map_one r.eval) (map_zero r.eval)

theorem jet_b : jet P r.b = (0,1) := by
  change r.derivative r.b = _
  rw [derivative_of P 0 0 1 (x:=r.b) (by
    change r.b=0+(r.a*0+r.b*1)
    rw [mul_one,mul_zero,zero_add,zero_add])]
  exact Prod.ext (map_zero r.eval) (map_one r.eval)

theorem jet_fixed (z : r.base) (x : S) :
    jet P (z.val*x) = (r.eval z.val * (jet P x).1,r.eval z.val * (jet P x).2) := derivative_fixed P z x

#print axioms jet
#print axioms jet_b
end Reflection
end HigherReconstruction.ResidueDual.Node
