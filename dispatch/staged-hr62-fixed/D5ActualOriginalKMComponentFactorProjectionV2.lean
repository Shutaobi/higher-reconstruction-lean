import D5ActualClosedVPivotFactorOnAxis
import HROriginalKMClosedVChainBranchScheme
import HROriginalKMClosedFirstRatioComponentScheme

/-! Dense affine test on each of the five literal marked exceptional
P1s, for each of the five original relative projective factors.
The none index here is the fifth geometric component, not e0. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalPublishedCompletedAmbient HROriginalPublishedNamedFibre HROriginalRawFiveGenerators
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent
open HROriginalKMClosedVPolynomial HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def actualKMComponentLineToClosed : Option (Fin 4) →
    (markedP1 K ⟶ publishedCompletedFieldFibre K c i hi (residue c))
  | none => closedFirstRatioComponentToActualFibre K c i hi
  | some a => closedVChainBranchToActualFibre K c i hi a

def actualKMComponentChosenSide : Option (Fin 4) → Bool
  | none => true
  | some _ => false

def actualKMComponentChosenPivot : Option (Fin 4) → Fin 5
  | none => 2
  | some a => a.castSucc

def actualKMComponentFactorProjection (j a : Option (Fin 4)) : markedP1 K ⟶ markedP1 K :=
  actualKMComponentLineToClosed K c i hi a ≫ actualCompletedClosedFactor K c i hi j

def actualKMComponentFactorPolynomial (j : P1Slot) : Option (Fin 4) → Polynomial K
  | none => closedVActualTranslatedTwo K c i hi (actualClosedVPivotFactorCoordinate K c i hi 2 j)
  | some a => closedVActualLeftBranch K c i hi a
      (actualClosedVPivotFactorCoordinate K c i hi a.castSucc j)

theorem actualKMComponentFactorProjection_affine_read (j a : Option (Fin 4)) :
    lineInclude K (actualKMComponentChosenSide a) ≫ actualKMComponentFactorProjection K c i hi j a =
      lineTestChart (MvPolynomial.C : K →+* LineAffineRing K)
        (closedOrdinaryPolynomialToLine K (actualKMComponentFactorPolynomial K c i hi j a)) ≫
      lineInclude K (actualCanonicalVRawPivotMark (actualKMComponentChosenPivot a) j) := by
  cases a with
  | none =>
    change lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi ≫
      actualCompletedClosedFactor K c i hi j = _
    rw [← Category.assoc, closedFirstRatioComponentToActualFibre_right]
    simpa only [Category.assoc] using
      actualClosedVPivotFactor_on_axis K c i hi 2 true 1 (closedVTranslatedTwo_kills K) j
  | some a =>
    change lineInclude K false ≫ closedVChainBranchToActualFibre K c i hi a ≫
      actualCompletedClosedFactor K c i hi j = _
    rw [← Category.assoc, closedVChainBranchToActualFibre_left]
    simpa only [Category.assoc] using
      actualClosedVPivotFactor_on_axis K c i hi a.castSucc false 0 (closedVLeftAxis_kills K a) j

#print axioms actualKMComponentFactorProjection_affine_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
