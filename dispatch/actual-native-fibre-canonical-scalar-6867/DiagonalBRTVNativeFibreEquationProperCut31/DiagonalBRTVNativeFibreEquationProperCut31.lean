import HigherReconstruction.DiagonalBRTVQuotient
import HigherReconstruction.DiagonalBRTVNativeAmbientEquationSingletonRegular31

/-! The equation of a nonzero actual fibre is a nonunit: its image
along the recorded quotient map is zero. Read this as membership in
the original ambient maximal ideal, then apply the existing regular
singleton proof to the same equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u v w
variable {k : Type u} {I : Type v} [Field k] {R : Type w} [CommRing R] [Algebra k R]
variable {F : P k I} [Nontrivial R]

theorem actualFibreEquation_not_isUnit31 (s : Fibre k R F) : ¬ IsUnit F := by
  intro hF
  have hu : IsUnit (s.π F) := hF.map s.π.toRingHom
  rw [s.kill] at hu
  exact not_isUnit_zero hu

theorem actualFibreEquation_mem_maximalIdeal31 [IsLocalRing (P k I)]
    (s : Fibre k R F) : F ∈ IsLocalRing.maximalIdeal (P k I) := by
  change ¬ IsUnit F
  exact actualFibreEquation_not_isUnit31 s

theorem actualFibreEquation_singletonRegular31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) : Depth.Regular (P k I) [F] :=
  actualAmbientEquation_singletonRegular31 a (actualFibreEquation_mem_maximalIdeal31 s)

#print axioms actualFibreEquation_not_isUnit31
#print axioms actualFibreEquation_mem_maximalIdeal31
#print axioms actualFibreEquation_singletonRegular31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
