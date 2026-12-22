import D5ActualOriginalResidualFibreWireZ
import D5ActualPivotFibreEquation
import Mathlib.Algebra.BigOperators.Fin

/-! In the same original residual chart over any chosen residue scalar
map, the two-variable fibre polynomial is killed because the *same*
original Ẑ is fixed. The true evaluated b_j remain in their same
order. The needed coefficient equality is not guessed from a central
fibre, and the target commutative ring need not be reduced. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u
variable {K F A : Type u} [Field K] [Field F] [CommRing A]
variable (r : Fin 5) (b : Fin 5 → F) (Z : F)
variable (scalar : F →+* A) (ψ : EAt K r →+* A)

def originalResidualFibreMap : MvPolynomial Bool F →+* A :=
  MvPolynomial.eval₂Hom scalar (fun j => if j then ψ (qAt K r) else ψ (pAt K r))

private theorem originalSuffixAt_prod (K : Type u) [Field K] (r : Fin 5) :
    suffixAt K r = ∏ j : Fin 5, if r < j then ell K j else 1 := by
  rw [Fin.prod_univ_five]
  rfl

private theorem originalResidualFibreMap_v :
    originalResidualFibreMap r scalar ψ (actualPivotFibreV b r) =
      ψ (pAt K r) * ψ (qAt K r) - scalar (b r) := by
  rw [actualPivotFibreV, map_sub, map_mul]
  change originalResidualFibreMap r scalar ψ (MvPolynomial.X false) *
    originalResidualFibreMap r scalar ψ (MvPolynomial.X true) -
    originalResidualFibreMap r scalar ψ (MvPolynomial.C (b r)) = _
  simp only [originalResidualFibreMap, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    Bool.false_eq_true, if_false, if_true]

private theorem originalResidualFibreMap_suffix
    (roots : ∀ j, ψ (eAtCoeff K r (MvPolynomial.X (some j))) = scalar (b j)) :
    originalResidualFibreMap r scalar ψ (∏ j : Fin 5,
      if r < j then actualPivotFibreV b r + MvPolynomial.C (b j) else 1) =
      ψ (eAtCoeff K r (suffixAt K r)) := by
  rw [originalSuffixAt_prod, map_prod, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h : r < j
  · rw [if_pos h, if_pos h, map_add, originalResidualFibreMap_v]
    change ψ (pAt K r) * ψ (qAt K r) - scalar (b r) +
        originalResidualFibreMap r scalar ψ (MvPolynomial.C (b j)) =
      ψ (eAtCoeff K r (MvPolynomial.X none + MvPolynomial.X (some j)))
    rw [show originalResidualFibreMap r scalar ψ (MvPolynomial.C (b j)) = scalar (b j) from
      MvPolynomial.eval₂Hom_C _ _ _, map_add, map_add, roots]
    change _ = ψ (residualPivotV K r) + scalar (b j)
    rw [residualPivotV_reads, map_sub, map_mul, roots]
  · rw [if_neg h, if_neg h, map_one, map_one, map_one]

theorem originalResidualFibreEquation_killed
    (roots : ∀ j, ψ (eAtCoeff K r (MvPolynomial.X (some j))) = scalar (b j))
    (fixedZ : ψ (originalPivotSurfaceScalar K r (originalWireZMark K)) = scalar Z) :
    originalResidualFibreMap r scalar ψ (actualPivotFibreEquation b r Z) = 0 := by
  have q : originalResidualFibreMap r scalar ψ (actualPivotFibreQ : MvPolynomial Bool F) =
    ψ (qAt K r) := MvPolynomial.eval₂Hom_X' _ _ _
  have z : originalResidualFibreMap r scalar ψ (MvPolynomial.C Z) = scalar Z :=
    MvPolynomial.eval₂Hom_C _ _ _
  have he := fixedZ
  rw [originalResidualFibreWireZ_reads, map_sub, map_mul, map_pow, map_sub, map_mul, roots] at he
  rw [actualPivotFibreEquation, map_sub, map_mul, map_add, map_pow,
    originalResidualFibreMap_suffix r b scalar ψ roots, originalResidualFibreMap_v r b scalar ψ, q, z]
  exact sub_eq_zero.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

#print axioms originalResidualFibreEquation_killed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
