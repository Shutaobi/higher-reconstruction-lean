import HROriginalKMPublishedCompletedIrreducible
import HROriginalKMReducedStructureSheaf
import HROriginalKMPublishedCompletedSourceStalkDomain
import HROriginalKMActualCompletedTargetNormal

/-! The same published completed original contraction has integral
source and target under the already stated standard commutative algebra
inputs. Irreducibility uses the actual isomorphic dense opens; reducedness
uses the actual structure sheaf and regular stalks. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas HROriginalKMArcSmoothCharts
open HROriginalKMCompletedNoetherianInput HROriginalKMReducedStructureSheaf
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalCompletedContraction_integralSourceTarget
    (disk : FormalDiskRegular_032C_0AFS.{u})
    (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (tag07PX : G_Ring_07PX.{u}) (tag0AH2 : RegularCompletion_0AH2.{u})
    (tag07C1 : RegularBaseChange_07C1.{u}) (tag0H7S : RegularAscends_0H7S.{u})
    (tag00NP : RegularLocalDomain_00NP.{u})
    (regular : RegularParameter K) (cm : HypersurfaceCM K) (serre : Serre (S K)) :
    IsDomain (Local.BaseRing c) ∧ IrreducibleSpace (publishedIndependentCompleted K c i hi) ∧
      ∀ U : (publishedIndependentCompleted K c i hi).Opens,
        IsReduced Γ(publishedIndependentCompleted K c i hi, U) := by
  have hR := actualD5CompletedTarget_domain_of_namedInputs K c tag0316 regular cm serre
  refine ⟨hR, publishedCompleted_irreducible K c i hi hR, ?_⟩
  intro U
  exact schemeSections_reduced_of_stalkDomains (publishedIndependentCompleted K c i hi)
    (publishedIndependentCompleted_stalkDomain_of_namedInputs K c i hi disk poly
      tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP) U

#print axioms originalCompletedContraction_integralSourceTarget
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
