import D5ActualOriginalTargetCoefficientPolynomialFlat
import D5ActualOriginalTargetTwoCoefficients
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! Actual flatness of the original wire target over the actual
ordered Cartan parameters. The proof uses the verified
two-coordinate monic quotient over B[Ẑ,Ŷ] and its actual
scalar tower, not a different domain or an arbitrary map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable (R : Type u) [CommRing R]

private def actualPairFinTwoLinear : (R × R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := fun i => Fin.cases x.1 (fun _ => x.2) i
  invFun f := (f 0,f 1)
  left_inv := by intro x; cases x; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl
  map_add' := by intro a b; funext i; fin_cases i <;> rfl
  map_smul' := by intro a x; funext i; fin_cases i <;> rfl

theorem actualScalarPair_flat : Module.Flat R (R × R) := by
  letI : Module.Free R (Fin 2 → R) := Module.Free.of_basis (Pi.basisFun R (Fin 2))
  exact Module.Flat.of_linearEquiv (actualPairFinTwoLinear R)
end HigherReconstruction.D5ActualAffine

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HROriginalKMOriginalCartanBase HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

theorem originalTarget_flat_over_actualCartan :
    letI : Algebra (OriginalParameters K) (Surface K) := (originalBToSurface K).toAlgebra
    Module.Flat (OriginalParameters K) (Surface K) := by
  letI : Algebra (OriginalParameters K) (Surface K) := (originalBToSurface K).toAlgebra
  letI : Algebra (OriginalParameters K) (Polynomial (Coeff K)) := (originalTargetCartanToCoeffPoly K).toAlgebra
  letI : Algebra (Polynomial (Coeff K)) (Surface K) := originalTargetPolynomialCoefficientAlgebra K
  letI : IsScalarTower (OriginalParameters K) (Polynomial (Coeff K)) (Surface K) :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (RingHom.congr_fun (originalTargetPolynomialCoefficients_reads_same_Cartan K) a).symm)
  letI : Module.Flat (OriginalParameters K) (Polynomial (Coeff K)) := originalTargetCoeffZY_flat K
  letI : Module.Flat (Polynomial (Coeff K)) (Polynomial (Coeff K) × Polynomial (Coeff K)) :=
    actualScalarPair_flat (Polynomial (Coeff K))
  letI : Module.Flat (Polynomial (Coeff K)) (Surface K) :=
    Module.Flat.of_linearEquiv (originalTargetTwoCoefficients K).symm
  exact actualFlat_through_algebra (OriginalParameters K) (Polynomial (Coeff K)) (Surface K)

#print axioms HigherReconstruction.D5ActualAffine.actualScalarPair_flat
#print axioms originalTarget_flat_over_actualCartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
