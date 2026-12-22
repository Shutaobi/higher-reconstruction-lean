import HROriginalKMPublishedClosedFibreExactResidueIso
import HROriginalKMClosedFibreStacks01XD
import HROriginalKMCompletedActualClosedNeighborhood
import HROriginalKMCompletedActualResidueTensorNakayama

/-!
# Actual same-residue data for the named top-degree comparison

This is exactly the residue square and algebra used by the
classical theorem Stacks 0EX3(3), for the same original completed
contraction and the same nonreduced closed fibre. The certificate
contains the genuine canonical quotient-base pullback, the
identification with the original ground-field model over both
coordinates, the literal structure-sheaf Čech calculation, and
the finite module inference at the end. It contains no invented
definition of R¹, formal derived comparison, flatness of the
residue morphism, or statement about End(T).
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalKMPrincipalRingScheme HROriginalPublishedIndependentCompleted
open HigherReconstruction.HROriginalKMPullbackIsoChangeTest
universe u v
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
attribute [local instance] actualCompletedResidueAlgebra

local notation "ρm" => (actualCompletedMaxResidueRead K c)

structure PublishedCompletedTopDegreeResidueData where
  canonicalSquare :
    IsPullback (publishedCompletedFieldFibre_toGraph K c i hi ρm)
      (publishedCompletedFieldFibre_toField K c i hi ρm)
      (publishedIndependentCompletedContraction K c i hi) (exactSpecMap ρm)
  scalarComparison :
    Compatibility (publishedCompletedFieldFibre_toGraph K c i hi (residue c))
      (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (publishedCompletedFieldFibre_toGraph K c i hi ρm)
      (publishedCompletedFieldFibre_toField K c i hi ρm)
      (actualCompletedClosedResidueSpecIso K c)
  sameResidueMap :
    (actualCompletedClosedResidueSpecIso K c).hom ≫ exactSpecMap ρm = exactSpecMap (residue c)
  namedCechComparison : PublishedClosedFibreStacks01XDInputs K c i hi
  localNeighbourhood : ∀ (U : (Spec (CommRingCat.of (Local.BaseRing c))).Opens),
    originalCompletedClosedResiduePoint c ∈ U → U = ⊤
  finiteResidueTensorInference :
    ∀ (M : Type v) [AddCommGroup M] [Module (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M],
      Subsingleton (K ⊗[Local.BaseRing c] M) → Subsingleton M

def publishedCompletedTopDegreeResidueData : PublishedCompletedTopDegreeResidueData.{u,v} K c i hi where
  canonicalSquare := publishedCompletedResidueFibre_isPullback K c i hi (originalCompletedClosedResiduePoint c)
  scalarComparison := actualCompletedClosedFibreResidueComparison K c i hi
  sameResidueMap := actualCompletedClosedResidueSpecIso_reads K c
  namedCechComparison := publishedClosedFibreStacks01XD_applicability K c i hi
  localNeighbourhood := originalCompletedClosedResidue_neighborhood_eq_top c
  finiteResidueTensorInference := originalCompletedFiniteModule_zero_of_residue_tensor c

#print axioms publishedCompletedTopDegreeResidueData
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
