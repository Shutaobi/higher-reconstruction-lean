import HROriginalKMClosedVBranchRingSurjections
import HROriginalKMClosedVChainBranchScheme
import HROriginalKMClosedFirstRatioComponentScheme
import HROriginalKMNativeQuotientClosed

/-! The actual affine restrictions of the five component maps
are closed immersions in the existing topology+stalk sense.
These are their original quotient ring morphisms. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent
open HROriginalKMPrincipalRingScheme HROriginalKMNativeQuotientClosed
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem actualBranchNativeClosed {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) (h : Function.Surjective g) :
    Topology.IsClosedEmbedding (exactSpecMap g).base ∧
      ∀ x, Function.Surjective (((exactSpecMap g).stalkMap x).hom) :=
  ⟨nativeSpec_surjection_closed _ _ (CommRingCat.ofHom g) h,
    nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom g) h⟩

theorem closedVChainLeftNativeClosed (j : Fin 4) :
    Topology.IsClosedEmbedding (closedVChainBranchLeftMap K c i hi j).base ∧
      ∀ x, Function.Surjective ((closedVChainBranchLeftMap K c i hi j).stalkMap x).hom :=
  actualBranchNativeClosed ((closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi j))
    ((closedOrdinaryPolynomialToLine_surjective K).comp (closedVActualLeftBranch_surjective K c i hi j))

theorem closedVChainRightNativeClosed (j : Fin 4) :
    Topology.IsClosedEmbedding (closedVChainBranchRightMap K c i hi j).base ∧
      ∀ x, Function.Surjective ((closedVChainBranchRightMap K c i hi j).stalkMap x).hom :=
  actualBranchNativeClosed ((closedOrdinaryPolynomialToLine K).comp (closedVActualRightBranch K c i hi j))
    ((closedOrdinaryPolynomialToLine_surjective K).comp (closedVActualRightBranch_surjective K c i hi j))

theorem closedFirstRatioSixthNativeClosed :
    Topology.IsClosedEmbedding (closedFirstRatioComponentLeft K c i hi).base ∧
      ∀ x, Function.Surjective ((closedFirstRatioComponentLeft K c i hi).stalkMap x).hom :=
  actualBranchNativeClosed ((closedOrdinaryPolynomialToLine K).comp (closedSixthFieldPolynomialEquiv K c i hi).toRingHom)
    ((closedOrdinaryPolynomialToLine_surjective K).comp (closedSixthFieldPolynomialEquiv K c i hi).surjective)

theorem closedFirstRatioVTwoNativeClosed :
    Topology.IsClosedEmbedding (closedFirstRatioComponentRight K c i hi).base ∧
      ∀ x, Function.Surjective ((closedFirstRatioComponentRight K c i hi).stalkMap x).hom :=
  actualBranchNativeClosed ((closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi))
    ((closedOrdinaryPolynomialToLine_surjective K).comp (closedVActualTranslatedTwo_surjective K c i hi))

#print axioms closedVChainLeftNativeClosed
#print axioms closedVChainRightNativeClosed
#print axioms closedFirstRatioSixthNativeClosed
#print axioms closedFirstRatioVTwoNativeClosed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
