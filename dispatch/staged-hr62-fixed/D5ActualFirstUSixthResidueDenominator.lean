import D5ActualFirstWireUSecondPolynomial
import D5ActualMvPolynomialRelativeJet

/-! The U residue denominator is the derivative of the actual
second equation with respect to the retained X̂. On the exact
sixth U chart it is H, and H is already verified to be a unit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]

def firstUOriginalRetainedJet (g : OldUBase K →+* R) (x : R) :
    Polynomial (OldUBase K) →+* TrivSqZeroExt R R :=
  Polynomial.eval₂RingHom ((TrivSqZeroExt.inlHom R R).comp g) ((x,1) : TrivSqZeroExt R R)

private theorem firstUOriginalRetainedJet_C (g : OldUBase K →+* R) (x : R) (a : OldUBase K) :
    firstUOriginalRetainedJet K g x (Polynomial.C a) = TrivSqZeroExt.inl (g a) :=
  Polynomial.eval₂_C _ _
private theorem firstUOriginalRetainedJet_X (g : OldUBase K →+* R) (x : R) :
    firstUOriginalRetainedJet K g x Polynomial.X = (x,1) :=
  Polynomial.eval₂_X _ _

def firstUOriginalResidueDenominator (g : OldUBase K →+* R) (x : R) : R :=
  (firstUOriginalRetainedJet K g x
    (boolLinearIncidenceEval false (oldUV K) (firstUActualMonicOffset K) (firstUProdWireC K))).snd

theorem firstUOriginalResidueDenominator_eq (g : OldUBase K →+* R) (x : R) :
    firstUOriginalResidueDenominator K g x = g (oldUH K) := by
  unfold firstUOriginalResidueDenominator
  rw [firstUActual_second_eliminated_equation, map_add, map_mul, map_sub,
    firstUOriginalRetainedJet_X, firstUOriginalRetainedJet_C, firstUOriginalRetainedJet_C,
    firstUOriginalRetainedJet_C]
  change ((x - g (oldUP K)) * 0 + g (oldUH K) * (1 - 0)) + 0 = g (oldUH K)
  simp

def firstUSixthCoeff : OldUBase K →+* OldUPrincipal K :=
  (oldUPrincipalRead K).comp (oldUCoeff K)
def firstUSixthRetained : OldUPrincipal K :=
  oldUPrincipalRead K (oldUA K + oldUCoeff K (oldUP K))

theorem firstUSixthActualResidueDenominator_unit [CharZero K] :
    IsUnit (firstUOriginalResidueDenominator K (firstUSixthCoeff K) (firstUSixthRetained K)) := by
  rw [firstUOriginalResidueDenominator_eq]
  exact actual_oldU_H_unit_on_universal_Pu K

#print axioms firstUOriginalResidueDenominator_eq
#print axioms firstUSixthActualResidueDenominator_unit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
