import HigherReconstruction.PeifferKoszulAxis

/-! # Exact right global dimension three of the completed node endomorphism algebra
The sign module is the actual map through the crossed-module quotient,
restricted to s=0. Its second syzygy cannot be projective. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite PowerSeries
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ]

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)

def signPoint : Λᵐᵒᵖ →+* k where
  toFun b := constantCoeff (Y.sign (unop b))
  map_one' := by rw [unop_one,map_one,map_one]
  map_zero' := by rw [unop_zero,map_zero,map_zero]
  map_mul' b c := by rw [unop_mul,map_mul,map_mul,mul_comm]
  map_add' b c := by rw [unop_add,map_add,map_add]

theorem point_coeff (x : S) : Y.signPoint (Y.coefficients x) = r.originMap x :=
  congrArg constantCoeff (Y.sign_j x)

variable [NeZero (2:k)]
theorem point_quotient (a : Λ) :
    Y.signPoint (op a) = constantCoeff (Y.series (W.fragment.q a)) := rfl

omit [NeZero (2:k)] in
theorem point_scalar (a : k) :
    Y.signPoint (algebraMap k Λᵐᵒᵖ a) = a := by
  change constantCoeff (Y.sign (algebraMap k Λ a)) = a
  rw [Y.sign.commutes]
  exact constantCoeff_C _

theorem point_obstruction (P : r.Axes) :
    letI := Restriction.scalars Y.signPoint k
    ¬Syzygy Λᵐᵒᵖ 2 k := by
  letI := Restriction.scalars Y.signPoint k
  intro s
  letI := Restriction.scalars Y.coefficients k
  have agree (x : S) (a : k) : x • a = r.originMap x * a :=
    congrArg (· * a) (Y.point_coeff x)
  exact Reflection.obstruction P agree (ExtTest.syzygy k 2
    (Restriction.lower Y.coefficients k Y.skewPair.free 2 s))

end Auslander

def ExactThree (A : Type u) [Ring A] : Prop :=
  ThirdProjective A ∧ ¬∀ (V : Type u) [AddCommGroup V] [Module A V], Syzygy A 2 V

theorem exact_of_axes {r : Reflection k S} [NeZero (2:k)]
    {W : IdempotentWords k Λ} (Y : Auslander W r) (P : r.Axes)
    (g : ThirdProjective S) : ExactThree Λᵐᵒᵖ := by
  refine ⟨Y.third g,fun low => ?_⟩
  letI := Restriction.scalars Y.signPoint k
  exact Y.point_obstruction P (low k)

attribute [local instance] Reflection.ownAlgebra
abbrev Reflection.ThreeActual (r : Reflection k S) := ExactThree r.Eᵐᵒᵖ

theorem exact_axes {r : Reflection k S} [NeZero (2:k)]
    (P : r.Axes) (g : ThirdProjective S) : r.ThreeActual :=
  exact_of_axes (Reflection.auslander P) P g

theorem exact_three (k : Type u) [Field k] [NeZero (2:k)] :
    (reflection k).ThreeActual :=
  exact_axes (axes k) (third_series k)

#print axioms Auslander.point_obstruction
#print axioms exact_three
end HigherReconstruction.ResidueDual.Node
