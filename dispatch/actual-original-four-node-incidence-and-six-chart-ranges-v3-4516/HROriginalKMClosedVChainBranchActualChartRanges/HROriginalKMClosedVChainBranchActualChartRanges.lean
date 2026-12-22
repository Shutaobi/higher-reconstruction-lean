import HROriginalKMClosedVActualBranchDenReads
import HROriginalKMClosedVChainBranchScheme
import HROriginalKMClosedFibreChartInverseRange

/-! Exact inverse images of all six original chart opens on each
affine half of each of the four genuine chain components. This
is a Scheme-range assertion about the already constructed
component morphisms, with the zero tests retained. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs HROriginalPublishedNamedFibre
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)
variable (b : Option (Fin 5))

def closedVChainLeftChartDen : LineAffineRing K :=
  if b=some j.castSucc then 1 else if b=some j.succ then lineX K else 0

def closedVChainRightChartDen : LineAffineRing K :=
  if b=some j.succ then 1 else if b=some j.castSucc then lineX K else 0

theorem closedVChainBranchLeftMap_preimage :
    (closedVChainBranchLeftMap K c i hi j ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base =
      (↑(PrimeSpectrum.basicOpen (closedVChainLeftChartDen K j b)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  let f := (closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi j)
  have h := publishedCompletedClosedChart_test_preimage K c i hi (some j.castSucc) b f
  change (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base = _
  rw [h]
  have hv : f (originalSixFieldPairFstDen K c i hi (residue c) (some j.castSucc) b) = closedVChainLeftChartDen K j b := by
    change closedOrdinaryPolynomialToLine K (closedVActualLeftBranch K c i hi j
      (originalSixFieldPairFstDen K c i hi (residue c) (some j.castSucc) b)) = _
    rw [closedVActualLeftBranch_den]
    unfold closedVChainLeftChartDen
    by_cases h₀ : b=some j.castSucc
    · rw [if_pos h₀, if_pos h₀, map_one]
    · rw [if_neg h₀, if_neg h₀]
      by_cases h₁ : b=some j.succ
      · rw [if_pos h₁, if_pos h₁, closedOrdinaryPolynomialToLine_X]
      · rw [if_neg h₁, if_neg h₁, map_zero]
  rw [hv]

theorem closedVChainBranchRightMap_preimage :
    (closedVChainBranchRightMap K c i hi j ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base =
      (↑(PrimeSpectrum.basicOpen (closedVChainRightChartDen K j b)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  let f := (closedOrdinaryPolynomialToLine K).comp (closedVActualRightBranch K c i hi j)
  have h := publishedCompletedClosedChart_test_preimage K c i hi (some j.succ) b f
  change (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base = _
  rw [h]
  have hv : f (originalSixFieldPairFstDen K c i hi (residue c) (some j.succ) b) = closedVChainRightChartDen K j b := by
    change closedOrdinaryPolynomialToLine K (closedVActualRightBranch K c i hi j
      (originalSixFieldPairFstDen K c i hi (residue c) (some j.succ) b)) = _
    rw [closedVActualRightBranch_den]
    unfold closedVChainRightChartDen
    by_cases h₀ : b=some j.succ
    · rw [if_pos h₀, if_pos h₀, map_one]
    · rw [if_neg h₀, if_neg h₀]
      by_cases h₁ : b=some j.castSucc
      · rw [if_pos h₁, if_pos h₁, closedOrdinaryPolynomialToLine_X]
      · rw [if_neg h₁, if_neg h₁, map_zero]
  rw [hv]

#print axioms closedVChainBranchLeftMap_preimage
#print axioms closedVChainBranchRightMap_preimage
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
