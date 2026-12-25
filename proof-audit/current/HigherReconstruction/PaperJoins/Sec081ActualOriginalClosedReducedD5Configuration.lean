import HigherReconstruction.PaperJoins.Sec081ActualAllFiveD5ComponentsClosed
import HigherReconstruction.PaperJoins.Sec081ActualFiveD5ComponentsCoverClosedFibre
import HigherReconstruction.PaperJoins.Sec081ActualD5ExhaustiveIntersectionGraph
import HigherReconstruction.PaperJoins.Sec081ActualD5FourNodesDistinct
import HigherReconstruction.PaperJoins.Sec081ActualD5ReducedNodeSchemeIntersection
import HigherReconstruction.PaperJoins.Sec081ActualD5FourNodesSameNativeAxisPresentation

/-! The full literal reduced D5 configuration of the original contraction.
Every marked component is a closed copy of the standard P¹. Every scheme
point is covered, every pairwise intersection is one of the prescribed
four distinct nodes, with the exact reduced intersection ring identified
on its own chart, and the scalar read of that identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedNamedFibre HROriginalKMClosedSixthMixedLaurent
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HigherReconstruction.PresentationIntersection
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

local instance actual81GeometryReducedNodeChartRing (r : Fin 5) :
    CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

/-- State the actual reduced node's quotient and scalar identification,
through the previously proved two native axis maps on this exact chart. -/
def ActualOriginal81ReducedNodeRingCondition (j : Fin 4) : Prop :=
  let D := originalActualD5NodePresentationPacket81 K c i hi j
  ∃ E : (ClosedVField K c i hi (actualD5NodeChartIndex81 j) ⧸
      (RingHom.ker D.F ⊔ RingHom.ker D.G)) ≃+* K,
    ∀ k : K, E (Ideal.Quotient.mk _ (D.P (MvPolynomial.C k))) = k

theorem actualOriginal81ReducedNodeRing (j : Fin 4) :
    ActualOriginal81ReducedNodeRingCondition K c i hi j := by
  unfold ActualOriginal81ReducedNodeRingCondition
  let E := originalActualD5ReducedNodeIntersection81 K c i hi j
  exact ⟨E.val,E.property⟩

/-- Set-theoretic coverage on all points, scheme-level closed immersions,
exhaustive intersection graph, pairwise distinct nodes, and actual reduced
intersection rings jointly; nothing merely rational-point-level. -/
structure ActualOriginal81ClosedD5Configuration : Prop where
  components : ∀ r : Fin 5,
    Topology.IsClosedEmbedding (closedVActualComponent K c i hi r).base ∧
      ∀ x, Function.Surjective ((closedVActualComponent K c i hi r).stalkMap x).hom
  cover : ∀ x : publishedCompletedFieldFibre K c i hi (residue c),
    ∃ (j : Fin 5) (z : markedP1 K), (closedVActualComponent K c i hi j).base z = x
  graph : ∀ (r s : Fin 5), r ≠ s →
    ∀ z : publishedCompletedFieldFibre K c i hi (residue c),
      z ∈ Set.range (closedVActualComponent K c i hi r).base ∧
      z ∈ Set.range (closedVActualComponent K c i hi s).base ↔
        ∃ j : Fin 4,
          ((closedVReducedTreeTail j = r ∧ closedVReducedTreeHead j = s) ∨
            (closedVReducedTreeTail j = s ∧ closedVReducedTreeHead j = r)) ∧
          z = (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K)
  distinct : ∀ j k : Fin 4, j ≠ k →
    (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ≠
      (closedVActualNode K c i hi k).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K)
  reducedNodes : ∀ j : Fin 4, ActualOriginal81ReducedNodeRingCondition K c i hi j

theorem actualOriginal81ClosedD5Configuration :
    ActualOriginal81ClosedD5Configuration K c i hi :=
  ⟨originalActualAllFiveD5ComponentsClosed81 K c i hi,
    originalFiveD5ComponentsCoverActualClosedFibre81 K c i hi,
    originalActualD5ExhaustiveNamedIntersectionGraph81 K c i hi,
    originalActualD5FourNodesPairwiseDistinct81 K c i hi,
    actualOriginal81ReducedNodeRing K c i hi⟩

#print axioms actualOriginal81ReducedNodeRing
#print axioms actualOriginal81ClosedD5Configuration
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
