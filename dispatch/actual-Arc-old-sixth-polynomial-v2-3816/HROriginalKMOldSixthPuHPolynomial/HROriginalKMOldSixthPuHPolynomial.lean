import HROriginalKMSecondChartOriginalSurfaceRing
import D5ActualKMUniversalSixthBaseFlat

/-! The true old sixth chart is the principal open at precisely
P_u H in the two-variable polynomial ring over the original Cartan
base. This is the already checked elimination, not merely a bare
field-algebra isomorphism after a different base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

local instance oldSixthPuHActualCartanAlgebra : Algebra (OriginalSixthBase K) (OldUBase K) :=
  (oldUSixthBScalar K).toAlgebra

def oldSixthPuHDenominator : OriginalSixthPolynomial K :=
  oldUBase_polynomial_over_originalB K (oldUPu K * oldUH K)

abbrev OldSixthPuHPolynomialRing := Localization.Away (oldSixthPuHDenominator K)

def oldSixthPuHLocalizationEquiv : OldUBasePuH K ≃+* OldSixthPuHPolynomialRing K :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (oldUPu K * oldUH K))
    (T := Submonoid.powers (oldSixthPuHDenominator K))
    (OldUBasePuH K) (OldSixthPuHPolynomialRing K)
    (oldUBase_polynomial_over_originalB K).toRingEquiv (Submonoid.map_powers _ _)

theorem oldSixthPuHLocalizationEquiv_read (a : OldUBase K) :
    oldSixthPuHLocalizationEquiv K (oldUBasePuHRead K a) =
      algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K)
        (oldUBase_polynomial_over_originalB K a) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (M := Submonoid.powers (oldUPu K * oldUH K))
    (T := Submonoid.powers (oldSixthPuHDenominator K))
    (S := OldUBasePuH K) (Q := OldSixthPuHPolynomialRing K)
    (j := (oldUBase_polynomial_over_originalB K).toRingEquiv) (Submonoid.map_powers _ _) a

def oldSixthPuHBaseScalar : OriginalParameters K →+* OldSixthPuHPolynomialRing K :=
  (algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K)).comp MvPolynomial.C

variable [CharZero K]

def oldSixthPuHPolynomialEquiv : OldUPrincipal K ≃+* OldSixthPuHPolynomialRing K :=
  (oldUPuEliminationEquiv K).trans (oldSixthPuHLocalizationEquiv K)

theorem oldSixthPuHPolynomialEquiv_exact_Cartan :
    (oldSixthPuHPolynomialEquiv K).toRingHom.comp
      ((originalSixthSurfaceScalar K).comp (originalBToSurface K)) =
      oldSixthPuHBaseScalar K := by
  rw [originalSixthSurfaceScalar_Cartan]
  apply RingHom.ext
  intro b
  change oldSixthPuHLocalizationEquiv K
      (oldUPuEliminationEquiv K (oldUBaseToPu K (oldUSixthBScalar K b))) =
    algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K) (MvPolynomial.C b)
  rw [oldUPuElimination_read, oldSixthPuHLocalizationEquiv_read]
  exact congrArg (algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K))
    ((oldUBase_polynomial_over_originalB K).commutes b)

#print axioms oldSixthPuHLocalizationEquiv_read
#print axioms oldSixthPuHPolynomialEquiv_exact_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
