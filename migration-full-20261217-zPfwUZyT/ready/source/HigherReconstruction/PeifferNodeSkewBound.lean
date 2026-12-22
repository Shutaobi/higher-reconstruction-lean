import HigherReconstruction.PeifferSkewTransfer
import HigherReconstruction.PeifferRegularSeries
import HigherReconstruction.PeifferNodeAuslander

/-! # Ordinary right global dimension ≤3 for the actual node endomorphism algebra
The involution acts on the second coordinate on passage to the
opposite ring. The extension is free but not central. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ]

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)

def coefficients : S →+* Λᵐᵒᵖ where
  toFun a := op (Y.j a)
  map_zero' := by rw [map_zero,op_zero]
  map_one' := by rw [map_one,op_one]
  map_add' a b := by rw [map_add,op_add]
  map_mul' a b := by rw [mul_comm a b,map_mul,op_mul]

theorem reverse (a b : S) :
    Y.coefficients a + Y.coefficients b * op Y.z = op (Y.pair (a,r.σ b)) := by
  change op (Y.j a) + op (Y.j b) * op Y.z = _
  rw [← op_mul,Y.twist,← op_add,Y.pure]

theorem coords_op : Function.Bijective
    (fun p : S × S => Y.coefficients p.1 + Y.coefficients p.2 * op Y.z) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    change Y.coefficients a + Y.coefficients b * op Y.z =
      Y.coefficients c + Y.coefficients d * op Y.z at e
    rw [Y.reverse,Y.reverse] at e
    have eq := Y.pair.injective (op_injective e)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    exact Prod.ext h₁ (r.σ.injective h₂)
  · intro q
    obtain ⟨⟨a,b⟩,e⟩ := Y.pair.surjective (unop q)
    exact ⟨(a,r.σ b), (Y.reverse a (r.σ b)).trans (by rw [r.involutive b,e,op_unop])⟩

variable [NeZero (2:k)]

def skewPair : SplitTwo Y.coefficients where
  z := op Y.z
  square := by rw [←op_mul,Y.sq,op_one]
  twist a := by
    refine ⟨r.σ a,?_⟩
    change op Y.z * op (Y.j a) = op (Y.j (r.σ a)) * op Y.z
    rw [←op_mul,←op_mul,Y.twist,r.involutive a]
  pair := Y.coords_op
  half := algebraMap k Λᵐᵒᵖ (2:k)⁻¹
  commute b := Algebra.commutes _ b
  sum := by
    rw [←map_add,← two_mul,mul_inv_cancel₀ (NeZero.ne (2:k)),map_one]

include Y in
theorem third (d : ThirdProjective S) : ThirdProjective Λᵐᵒᵖ := Y.skewPair.third k d
end Auslander

namespace Reflection
attribute [local instance] ownAlgebra
abbrev RightDimension (r : Reflection k S) := ThirdProjective r.Eᵐᵒᵖ

theorem axes_third {r : Reflection k S} [NeZero (2:k)] (P : r.Axes)
    (d : ThirdProjective S) : r.RightDimension :=
  (auslander P).third d
end Reflection

theorem node_third (k : Type u) [Field k] [NeZero (2:k)] :
    (reflection k).RightDimension :=
  Reflection.axes_third (axes k) (third_series k)

#print axioms Auslander.skewPair
#print axioms Auslander.third
#print axioms node_third
end HigherReconstruction.ResidueDual.Node

