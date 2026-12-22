import HigherReconstruction.PeifferPrimeSeries
import HigherReconstruction.PeifferNodeChain
import HigherReconstruction.PeifferKoszulPoint

/-! # Projection of box tails onto the invariant ring -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries IsLocalRing PrimeGrowth
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] [NeZero (2:k)]

namespace Reflection
variable (r : Reflection k S)

def evenPart : S →ₗ[r.base] r.base :=
  (LinearMap.fst r.base r.base r.anti).comp r.split.symm.toLinearMap

theorem evenPart_fixed (x : r.base) : r.evenPart x.val = x := by
  have h : r.split.symm x.val = (x,0) := by
    apply r.split.injective
    rw [r.split.apply_symm_apply,r.split_apply]
    exact (add_zero x.val).symm
  change (r.split.symm x.val).1=x
  rw [h]

theorem evenPart_pow (a : r.base) (n : ℕ) (y : S) :
    r.evenPart (a.val^n*y) = a^n*r.evenPart y := by
  rw [← Subalgebra.coe_pow]
  exact r.evenPart.map_smul (a^n) y

end Reflection

def moving (k : Type u) [Field k] : Fixed k :=
  ⟨_,Reflection.stable_axis k⟩

theorem terms (n : ℕ) (x : Fixed k) (h : rows k (n*2) x.val = 0) :
    ∃ y z t : Fixed k, x = (reflection k).squareA^n*y +
      ((reflection k).squareB^n*z+(moving k)^(2*n)*t) := by
  obtain ⟨y,z,t,e⟩ := tail_box _ _ h
  rw [Nat.mul_comm n 2,pow_mul,pow_mul (C X)] at e
  let r := reflection k
  change x.val = r.squareA.val^n*y + (r.squareB.val^n*z+
    (moving k).val^(2*n)*t) at e
  have p := congrArg r.evenPart e
  rw [r.evenPart_fixed,map_add,map_add,r.evenPart_pow,r.evenPart_pow,r.evenPart_pow] at p
  exact ⟨_,_,_,p⟩

attribute [local instance] fixed_local

theorem cubic (k : Type u) [Field k] [NeZero (2:k)] :
    Cubic k (maximalIdeal (Fixed k)) := by
  let r := reflection k
  let m := maximalIdeal (Fixed k)
  have cl := Reflection.parameters_closed (Reflection.stable_axis k)
  have u : r.squareA ∈ m := cl _ (by simp [Reflection.parameters,r])
  have v : r.squareB ∈ m := cl _ (by simp [Reflection.parameters,r])
  have s : moving k ∈ m := cl _ (by simp [Reflection.parameters,moving])
  refine ⟨2,fun n => ⟨(rows k (n*2)).comp r.base.val.toLinearMap,fun x hx => ?_⟩⟩
  obtain ⟨y,z,t,e⟩ := terms n x hx
  rw [e]
  exact Ideal.add_mem _
    ((m^n).mul_mem_right y (Ideal.pow_mem_pow u n))
    (Ideal.add_mem _
      ((m^n).mul_mem_right z (Ideal.pow_mem_pow v n))
      ((m^n).mul_mem_right t (Ideal.pow_le_pow_right (by omega : n ≤ 2*n)
        (Ideal.pow_mem_pow s (2*n)))))

theorem node_dimension (k : Type u) [Field k] [NeZero (2:k)] : Three (Fixed k) := by
  haveI := fixed_noetherian k
  exact PrimeGrowth.exact_three (cubic k) (lower k)

#print axioms cubic
#print axioms node_dimension
end HigherReconstruction.ResidueDual.Node
