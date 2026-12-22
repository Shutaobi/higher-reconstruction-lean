import D5ActualOriginalTargetQuadraticCoefficientMap
import HROriginalKMOriginalCartanBase
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The polynomial coefficient structure induced by the true
monic quotient is over the same original Cartan map. None of
the ordered bᵢ or the original Ẑ are renamed to a ratio
variable inside the geometry. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def originalTargetCoeffPolynomial : Coeff K ≃+* Polynomial (OriginalParameters K) :=
  (MvPolynomial.optionEquivLeft K (Fin 5)).toRingEquiv

def originalTargetCoeffRoots : OriginalParameters K →+* Coeff K :=
  (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom

theorem originalTargetCoeffPolynomial_on_roots :
    (originalTargetCoeffPolynomial K).toRingHom.comp (originalTargetCoeffRoots K) =
      Polynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change MvPolynomial.optionEquivLeft K (Fin 5)
      (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C k)) =
      Polynomial.C (MvPolynomial.C k)
    rw [MvPolynomial.rename_C]
    exact MvPolynomial.optionEquivLeft_C K (Fin 5) k
  · intro j
    change MvPolynomial.optionEquivLeft K (Fin 5)
      (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)) =
      Polynomial.C (MvPolynomial.X j)
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.optionEquivLeft_X_some K (Fin 5) j

theorem originalTargetCoeffPolynomial_Z :
    originalTargetCoeffPolynomial K (z K) = Polynomial.X :=
  MvPolynomial.optionEquivLeft_X_none K (Fin 5)

theorem originalTargetPolynomialCoefficients_reads_same_Cartan :
    (originalTargetFromPolynomialCoefficients K).comp
        ((Polynomial.C : Coeff K →+* Polynomial (Coeff K)).comp (originalTargetCoeffRoots K)) =
      originalBToSurface K := by
  refine RingHom.ext (fun (b : OriginalParameters K) => ?_)
  change originalTargetFromPolynomialCoefficients K (Polynomial.C (originalTargetCoeffRoots K b)) =
    Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (originalTargetCoeffRoots K b))
  exact originalTargetFromPolynomialCoefficients_reads_C K (originalTargetCoeffRoots K b)

#print axioms originalTargetCoeffPolynomial_on_roots
#print axioms originalTargetCoeffPolynomial_Z
#print axioms originalTargetPolynomialCoefficients_reads_same_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
