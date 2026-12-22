import D5ActualOriginalTargetMonicQuotient
import HROriginalKMOriginalCartanBase
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Read the actual original Cartan base in the monic Wire quotient.
The remaining coefficient ring is the one free Ẑ variable over
that very Cartan, not a different same-dimension polynomial ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def originalWireCoeffPolynomialOverCartan : Coeff K ≃+* Polynomial (OriginalParameters K) :=
  (MvPolynomial.optionEquivLeft K (Fin 5)).toRingEquiv

theorem originalWireCoeffPolynomialOverCartan_reads_Cartan :
    (originalWireCoeffPolynomialOverCartan K).toRingHom.comp
        (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom =
      Polynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalWireCoeffPolynomialOverCartan K
      (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a)) =
        Polynomial.C (MvPolynomial.C a)
    rw [MvPolynomial.rename_C]
    exact MvPolynomial.optionEquivLeft_C K (Fin 5) a
  · intro j
    change originalWireCoeffPolynomialOverCartan K
      (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)) =
        Polynomial.C (MvPolynomial.X j)
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.optionEquivLeft_X_some K (Fin 5) j

theorem originalWireCoeffPolynomialOverCartan_reads_Z :
    originalWireCoeffPolynomialOverCartan K (z K) = Polynomial.X :=
  MvPolynomial.optionEquivLeft_X_none K (Fin 5)

theorem originalTargetMonicQuotEquiv_reads_Cartan (b : OriginalParameters K) :
    originalTargetMonicQuotEquiv K (originalBToSurface K b) =
      Ideal.Quotient.mk (OriginalTargetMonicIdeal K)
        (Polynomial.C (Polynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) b))) :=
  originalTargetMonicQuotEquiv_coeff K (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) b)

#print axioms originalWireCoeffPolynomialOverCartan_reads_Cartan
#print axioms originalWireCoeffPolynomialOverCartan_reads_Z
#print axioms originalTargetMonicQuotEquiv_reads_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
