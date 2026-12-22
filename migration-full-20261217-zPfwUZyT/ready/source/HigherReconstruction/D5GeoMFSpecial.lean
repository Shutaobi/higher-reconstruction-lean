import HigherReconstruction.D5GeoMFModels

/-! Assemble the two induced maps into one parity-preserving algebra map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF
open Odd
variable {R W R' W' : Type u} [Ring R] [Algebra K R] [Ring W] [Algebra K W]
    [Ring R'] [Algebra K R'] [Ring W'] [Algebra K W']
    {F : MF S f m n} {X : Fold K R W} {Y : Fold K R' W'}

namespace Models
variable (D : Disk K S T) (P : Models F X) (Q : Models (D.reduce F) Y)

def linear : W →ₗ[K] W' :=
  Y.chart.toLinearMap.comp (((dE D P Q).prodMap (dU D P Q)).comp X.chart.symm.toLinearMap)

theorem linear_sum (a : R) (b : X.B) :
    linear D P Q (X.i a + b) = Y.i (dE D P Q a) + (dU D P Q b).val := by
  rw [← X.chart_sum]
  simp only [linear,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem linear_even (a : R) :
    linear D P Q (X.i a) = Y.i (dE D P Q a) := by
  simpa only [map_zero,Submodule.coe_zero,add_zero] using linear_sum D P Q a 0

theorem linear_odd (a : X.B) :
    linear D P Q a.val = (dU D P Q a).val := by
  simpa only [map_zero,zero_add] using linear_sum D P Q 0 a

theorem linear_one : linear D P Q 1=1 := by
  rw [← map_one X.i,linear_even,dE_one,map_one]

theorem linear_mul (a b : W) :
    linear D P Q (a*b) = linear D P Q a * linear D P Q b := by
  obtain ⟨r,u,hu,rfl⟩ := X.split a
  obtain ⟨s,v,hv,rfl⟩ := X.split b
  let x : X.B := ⟨u,hu⟩
  let y : X.B := ⟨v,hv⟩
  obtain ⟨c,hc,hc'⟩ := dU_mul D P Q x y
  change linear D P Q ((X.i r+x.val)*(X.i s+y.val)) =
    linear D P Q (X.i r+x.val) * linear D P Q (X.i s+y.val)
  rw [linear_sum,linear_sum,add_mul,mul_add,mul_add,map_add,map_add,map_add,
    ← map_mul,show X.i r*y.val=(X.L r y).val from rfl,
    show x.val*X.i s=(X.D s x).val from rfl,← hc,
    linear_even,linear_odd,linear_odd,linear_even,dE_mul,map_mul,dU_left,dU_right,hc',
    add_mul,mul_add,mul_add]
  rfl

def special : Fold.Special X Y where
  r := AlgHom.ofLinearMap (linear D P Q) (linear_one D P Q) (linear_mul D P Q)
  f := AlgHom.ofLinearMap (dE D P Q) (dE_one D P Q) (dE_mul D P Q)
  square := linear_even D P Q
  odd := by
    intro b h
    change linear D P Q b ∈ Y.B
    rw [show linear D P Q b = _ from linear_odd D P Q ⟨b,h⟩]
    exact (dU D P Q ⟨b,h⟩).property

theorem special_odd (x : X.B) : (special D P Q).reduce x=dU D P Q x :=
  Subtype.ext (linear_odd D P Q x)

end Models

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
