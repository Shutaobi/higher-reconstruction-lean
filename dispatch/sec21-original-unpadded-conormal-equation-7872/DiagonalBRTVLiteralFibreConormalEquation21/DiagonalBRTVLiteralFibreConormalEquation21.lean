import HigherReconstruction.DiagonalBRTVAffine
import HigherReconstruction.DiagonalBRTVQuotient
import Mathlib.RingTheory.Filtration

/-! Nonvanishing of the actual defining equation in the original
fibre kernel modulo its ambient maximal-ideal multiple. In the
codimension-one Bergh--Jorgensen input it is the same generator,
not a newly chosen coordinate, equation, or padded fibre. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem actualFibreEquation_not_mem_maximalMulKernel21 (a : Affine F) :
    F ∉ IsLocalRing.maximalIdeal (P k I) * RingHom.ker s.π := by
  rw [s.kernel]
  intro h
  obtain ⟨z,hz,e⟩ := Ideal.mem_mul_span_singleton.mp h
  have he : F*z = F := by
    first
    | exact (mul_comm F z).trans e
    | exact (mul_comm F z).trans e.symm
    | exact e
    | exact e.symm
  have hz₁ : z = (1 : P k I) := a.nonzerodivisor (he.trans (mul_one F).symm)
  subst z
  exact (show ¬ IsUnit (1 : P k I) from hz) isUnit_one

#print axioms actualFibreEquation_not_mem_maximalMulKernel21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
