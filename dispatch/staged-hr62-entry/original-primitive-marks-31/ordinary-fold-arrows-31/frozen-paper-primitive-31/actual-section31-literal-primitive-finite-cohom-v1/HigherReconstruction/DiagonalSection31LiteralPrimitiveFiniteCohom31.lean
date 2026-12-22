import HigherReconstruction.DiagonalMoritaPrimitive
import HigherReconstruction.HHBarCharHExtPolarInput
import HigherReconstruction.HHBarCharHExtPath
import HigherReconstruction.PeifferCountPoint

/-! Every degree of the actual chosen primitive dg End is finite.
The coordinates are the original even/odd HExt coordinates, transported
by the same literal modelPrimitive quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open PointRecovery.Morita (primitiveEnd)
open DiagonalClasses (H)

universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  (D : Data k I J)

theorem literal_primitive_cohom_finite31
    (sq : D.o.isSome = true → ∃ a : k, a*a = -1) (n : ℤ) :
    Module.Finite k (H (primitiveEnd D.blocks D.full_splits).c n) := by
  obtain ⟨a⟩ := Intrinsic.HEquiv.ofZigzag
    (D.layout.modelPrimitive sq D.ad D.full_splits)
  let e := (a.e n).symm.trans (ContactDescent.Small.coords D.reduced_deep.clean D.o.isSome n)
  exact Module.Finite.of_injective e.toLinearMap e.injective

#print axioms literal_primitive_cohom_finite31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
