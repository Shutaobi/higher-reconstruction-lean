import HigherReconstruction.PeifferNodeQuotient

/-! # The fixed subring, anti-invariants and averaging decomposition -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

def base : Subalgebra k S where
  carrier := {x | r.σ x = x}
  algebraMap_mem' := r.σ.commutes
  add_mem' := by
    intro x y hx hy
    exact (map_add r.σ x y).trans (congrArg₂ (·+·) hx hy)
  mul_mem' := by
    intro x y hx hy
    exact (map_mul r.σ x y).trans (congrArg₂ (·*·) hx hy)

def anti : Submodule r.base S where
  carrier := {x | r.σ x = -x}
  zero_mem' := (map_zero r.σ).trans neg_zero.symm
  add_mem' := by
    intro x y hx hy
    exact (map_add r.σ x y).trans ((congrArg₂ (·+·) hx hy).trans (neg_add x y).symm)
  smul_mem' := by
    intro c x hx
    change r.σ (c.val*x) = -(c.val*x)
    rw [map_mul,show r.σ c.val = c.val from c.property,show r.σ x = -x from hx,mul_neg]

theorem fixed (x : r.base) : r.σ x.val = x.val := x.property
theorem skew (x : r.anti) : r.σ x.val = -x.val := x.property

def add : (r.base × r.anti) →ₗ[r.base] S where
  toFun p := p.1.val + p.2.val
  map_add' := by
    intro p q
    change (p.1.val+q.1.val)+(p.2.val+q.2.val)=(p.1.val+p.2.val)+(q.1.val+q.2.val)
    abel
  map_smul' := by
    intro c p
    exact (mul_add c.val p.1.val p.2.val).symm

theorem add_apply (p : r.base × r.anti) : r.add p = p.1.val+p.2.val := rfl

theorem add_reflect (p : r.base × r.anti) : r.σ (r.add p) = p.1.val - p.2.val := by
  rw [add_apply, map_add, r.fixed, r.skew,sub_eq_add_neg]

variable [NeZero (2:k)]
theorem add_inj : Function.Injective r.add := by
  intro p q h
  have g := congrArg r.σ h
  rw [r.add_reflect,r.add_reflect] at g
  rw [r.add_apply,r.add_apply] at h
  have e : p.1.val = q.1.val := by
    apply sub_eq_zero.mp
    apply cancel_two k
    calc
      _ = (p.1.val+p.2.val)+(p.1.val-p.2.val) - ((q.1.val+q.2.val)+(q.1.val-q.2.val)) := by abel
      _ = 0 := by rw [h,g,sub_self]
  exact Prod.ext (Subtype.ext e) (Subtype.ext (add_left_cancel (e ▸ h : q.1.val+p.2.val = q.1.val+q.2.val)))

def half (k S : Type u) [Field k] [CommRing S] [Algebra k S] : S := algebraMap k S (2:k)⁻¹

theorem twice (x : S) : half k S * (x+x) = x := by
  rw [mul_add,← add_mul,half,← map_add,← two_mul,mul_inv_cancel₀ (NeZero.ne (2:k)),map_one,one_mul]

def plus (x : S) : r.base := ⟨half k S * (x+r.σ x),by
  change r.σ (half k S * (x+r.σ x)) = _
  rw [map_mul,map_add,r.involutive,half,r.σ.commutes,add_comm (r.σ x)]⟩

def minus (x : S) : r.anti := ⟨half k S * (x-r.σ x),by
  change r.σ (half k S * (x-r.σ x)) = _
  rw [map_mul,map_sub,r.involutive,half,r.σ.commutes,← neg_sub x (r.σ x),mul_neg]⟩

theorem decompose (x : S) : r.add (r.plus x,r.minus x) = x := by
  change half k S * (x+r.σ x) + half k S * (x-r.σ x) = x
  rw [← mul_add,show x+r.σ x+(x-r.σ x)=x+x by abel]
  exact twice x

def split : (r.base × r.anti) ≃ₗ[r.base] S :=
  LinearEquiv.ofBijective r.add ⟨r.add_inj,fun x => ⟨_,r.decompose x⟩⟩

theorem split_apply (p : r.base × r.anti) : r.split p = p.1.val+p.2.val := rfl
theorem split_reflect (p : r.base × r.anti) : r.σ (r.split p) = p.1.val - p.2.val := r.add_reflect p

example : Module k r.anti := inferInstance
example : IsScalarTower k r.base r.anti := inferInstance
#print axioms split
end Reflection
end HigherReconstruction.ResidueDual.Node
