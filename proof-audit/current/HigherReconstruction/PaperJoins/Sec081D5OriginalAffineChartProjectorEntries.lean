import HigherReconstruction.D5GeoPaths
import Mathlib.RingTheory.TensorProduct.Basic

set_option autoImplicit false

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct

universe u v w
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {W : Option Moment.V → Type w}
  [∀ k, AddCommGroup (W k)] [∀ k, Module R (W k)]

/-- On one actual chart use the summand injection at j and projection at i.
This uses the canonical End and Hom scalar-extension maps, not an End isomorphism.
Finite projectivity is needed for bijectivity, not for this equality. -/
theorem originalLocalChartEndEntry22
    (inc : ∀ k, W k →ₗ[R] P) (pr : ∀ k, P →ₗ[R] W k)
    (i j : Option Moment.V) (f : Module.End R P) (a : D) :
    ((pr i).baseChange D).comp
      (((LinearMap.tensorProductEnd R D P) (a ⊗ₜ[R] f)).comp ((inc j).baseChange D)) =
    (LinearMap.tensorProduct R D (W j) (W i))
      (a ⊗ₜ[R] ((pr i).comp (f.comp (inc j)))) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b x
  change (pr i).baseChange D
      (a • f.baseChange D ((inc j).baseChange D (b ⊗ₜ[R] x))) =
    a • (((pr i).comp (f.comp (inc j))).baseChange D (b ⊗ₜ[R] x))
  simp only [map_smul, LinearMap.baseChange_tmul, LinearMap.comp_apply]

#print axioms originalLocalChartEndEntry22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
