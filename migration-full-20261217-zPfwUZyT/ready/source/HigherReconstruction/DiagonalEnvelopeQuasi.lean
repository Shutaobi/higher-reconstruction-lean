import HigherReconstruction.DiagonalEnvelopeSubalgebra
import HigherReconstruction.DiagonalTensorPreserves

/-! # Quasi-isomorphism of absolute envelopes with both periods kept independent -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {b : I → P k I} {p q n : ℤ}

variable {A : DiagonalDGA.Algebra.{u,max u v} k}
    (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (hi : ∀ n, Function.Injective (α.f.app n))

theorem envelopeInclusion_injective (n : ℤ) :
    Function.Injective ((envelopeInclusion α hi).f.app n) :=
  Envelope.map_injective α hi n

theorem envelopeInclusion_quasi (h : Quasi α.f) :
    Quasi (envelopeInclusion α hi).f := by
  have he : Quasi (Envelope.map α) :=
    induced_quasi (Envelope.map_quasi₀ α h) (Envelope.map_quasi₀ α h)
  exact ⟨he.lift,he.detect⟩

#print axioms envelopeInclusion_injective
#print axioms envelopeInclusion_quasi
#check envelopeInclusion_quasi
end
end HigherReconstruction.DiagonalOrdinary
