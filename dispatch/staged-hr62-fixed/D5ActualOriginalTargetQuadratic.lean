import HROriginalKMWireBase
import D5ActualBoolPolynomialTower
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

/-! The actual target has no first projective ratio parameter.
In its fixed X̂,Ŷ,Ẑ,bᵢ coordinates, its genuine equation is
monic quadratic in X̂ over the same original coefficient ring
with Ŷ adjoined, hence a relative hypersurface rather than an
extra assumption of a different presentation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

def originalTargetQuadraticConst : Polynomial (Coeff K) :=
  -(Polynomial.C (p K) ^ 2) +
    (Polynomial.X - Polynomial.C (s K)) *
      (Polynomial.C (z K) * (Polynomial.X + Polynomial.C (s K)) +
        Polynomial.C (2 * sigma K 5))

def originalTargetQuadratic : Polynomial (Polynomial (Coeff K)) :=
  Polynomial.X ^ 2 + Polynomial.C (originalTargetQuadraticConst K)

theorem originalTargetQuadratic_reads_equation :
    boolTowerForward (Coeff K) (equation K) = originalTargetQuadratic K := by
  simp only [equation, x, y, originalTargetQuadratic, originalTargetQuadraticConst,
    map_add, map_sub, map_mul, map_neg, map_pow, boolTowerForward_C,
    boolTowerForward_false, boolTowerForward_true]
  ring

theorem originalTargetQuadratic_monic : (originalTargetQuadratic K).Monic := by
  unfold originalTargetQuadratic
  exact Polynomial.monic_X_pow_add_C (originalTargetQuadraticConst K) (by decide : (2 : ℕ) ≠ 0)

#print axioms originalTargetQuadratic_reads_equation
#print axioms originalTargetQuadratic_monic
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
