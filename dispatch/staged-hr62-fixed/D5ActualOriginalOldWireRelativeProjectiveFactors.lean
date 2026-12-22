import HROriginalKMIndependentOldRawWireOverPolynomial
import HROriginalKMRawAmbientFiveFactorGlobal
import HROriginalKMMarkedP1StandardCartesian

/-! The five literal pre-arc old projective maps, now over the same
original Wire surface rather than its polynomial ambient. Both
projections of the actual relative-line pullback are retained. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalRawAmbientFiveFactor HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance oldWireRelativeFactorRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)

abbrev originalOldWirePolynomialQuotient :
    HROriginalWireBase.Raw K →+* HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)

theorem originalOldRawFactor_over_wire_polynomial (j : Option (Fin 4)) :
    (independentOldRawInAmbient K ≫ rawAmbientToLine K j) ≫
      lineToBase (HROriginalWireBase.Raw K) =
    independentOldRawWireProjection K ≫ exactSpecMap (originalOldWirePolynomialQuotient K) := by
  rw [Category.assoc, rawAmbientToLine_over_polynomial]
  exact (independentOldRawWireProjection_over_polynomial K).symm

def originalOldWireRelativeProjectiveFactor (j : Option (Fin 4)) :
    independentOldRawScheme K ⟶ markedP1 (HROriginalWireBase.Surface K) :=
  (lineStandardBaseChange_isPullback (originalOldWirePolynomialQuotient K)).lift
    (independentOldRawInAmbient K ≫ rawAmbientToLine K j) (independentOldRawWireProjection K)
    (originalOldRawFactor_over_wire_polynomial K j)

theorem originalOldWireRelativeProjectiveFactor_reads_raw (j : Option (Fin 4)) :
    originalOldWireRelativeProjectiveFactor K j ≫
      lineStandardBaseChangeMap (originalOldWirePolynomialQuotient K) =
    independentOldRawInAmbient K ≫ rawAmbientToLine K j :=
  (lineStandardBaseChange_isPullback (originalOldWirePolynomialQuotient K)).lift_fst _ _ _

theorem originalOldWireRelativeProjectiveFactor_reads_wire (j : Option (Fin 4)) :
    originalOldWireRelativeProjectiveFactor K j ≫ lineToBase (HROriginalWireBase.Surface K) =
      independentOldRawWireProjection K :=
  (lineStandardBaseChange_isPullback (originalOldWirePolynomialQuotient K)).lift_snd _ _ _

#print axioms originalOldWireRelativeProjectiveFactor
#print axioms originalOldWireRelativeProjectiveFactor_reads_raw
#print axioms originalOldWireRelativeProjectiveFactor_reads_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
