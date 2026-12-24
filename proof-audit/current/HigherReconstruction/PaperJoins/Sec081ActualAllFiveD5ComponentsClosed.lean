import HROriginalKMClosedFirstRatioTorusLocalClosed
import HROriginalKMClosedCanonicalPullbackTransport
import HROriginalKMClosedVChainBranchGlobalClosed
import HROriginalKMClosedFibreActualComponentIncidence

/-! The fifth (first ratio) component, and all five genuine marked
components in the original closed fibre, are closed immersions.
Every local map is the already certified native quotient, and every
pullback is on its literal marked chart. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization
open HROriginalKMClosedAdjacentVPair
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

local instance actualFifthFibreChartOpen81 (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) a

private theorem actualFifthCanonicalLocalClosed81 (a : Option (Fin 5)) :
    Topology.IsClosedEmbedding
      (pullback.snd (closedFirstRatioComponentToActualFibre K c i hi)
        (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)).base ∧
      ∀ x, Function.Surjective
        ((pullback.snd (closedFirstRatioComponentToActualFibre K c i hi)
          (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)).stalkMap x).hom := by
  cases a with
  | none =>
    exact canonicalPullback_closed_read (closedFirstRatioWhole_sixth_cartesian K c i hi)
      (closedFirstRatioSixthNativeClosed K c i hi)
  | some r =>
    fin_cases r
    · exact canonicalPullback_closed_read
        (closedFirstRatioWhole_torus_cartesian K c i hi 0 (Or.inl rfl))
        (closedFirstRatioTorusMap_nativeClosed K c i hi 0 (Or.inl rfl))
    · exact canonicalPullback_closed_read
        (closedFirstRatioWhole_torus_cartesian K c i hi 1 (Or.inr (Or.inl rfl)))
        (closedFirstRatioTorusMap_nativeClosed K c i hi 1 (Or.inr (Or.inl rfl)))
    · exact canonicalPullback_closed_read (closedFirstRatioWhole_VTwo_cartesian K c i hi)
        (closedFirstRatioVTwoNativeClosed K c i hi)
    · exact canonicalPullback_closed_read (closedFirstRatioWhole_VThree_cartesian K c i hi)
        (closedFirstRatioVThree_nativeClosed K c i hi)
    · exact canonicalPullback_closed_read
        (closedFirstRatioWhole_torus_cartesian K c i hi 4 (Or.inr (Or.inr rfl)))
        (closedFirstRatioTorusMap_nativeClosed K c i hi 4 (Or.inr (Or.inr rfl)))

theorem originalActualFirstRatioComponentGloballyClosed81 :
    Topology.IsClosedEmbedding (closedFirstRatioComponentToActualFibre K c i hi).base :=
  (canonicalClosedCoverData (publishedCompletedNamedFibreCover K c i hi (residue c))
    (closedFirstRatioComponentToActualFibre K c i hi)).global_closed
      (fun a => (actualFifthCanonicalLocalClosed81 K c i hi a).1)

theorem originalActualFirstRatioComponentGlobalStalkSurjective81 (x : markedP1 K) :
    Function.Surjective ((closedFirstRatioComponentToActualFibre K c i hi).stalkMap x).hom :=
  (canonicalClosedCoverData (publishedCompletedNamedFibreCover K c i hi (residue c))
    (closedFirstRatioComponentToActualFibre K c i hi)).global_stalk_surj
      (fun a => (actualFifthCanonicalLocalClosed81 K c i hi a).2) x

theorem originalActualAllFiveD5ComponentsClosed81 (r : Fin 5) :
    Topology.IsClosedEmbedding (closedVActualComponent K c i hi r).base ∧
      ∀ x, Function.Surjective ((closedVActualComponent K c i hi r).stalkMap x).hom := by
  by_cases h : r.val < 4
  · rw [closedVActualComponent, dif_pos h]
    exact ⟨closedVChainBranch_globallyClosed K c i hi ⟨r.val,h⟩,
      closedVChainBranch_globalStalkSurjective K c i hi ⟨r.val,h⟩⟩
  · rw [closedVActualComponent, dif_neg h]
    exact ⟨originalActualFirstRatioComponentGloballyClosed81 K c i hi,
      originalActualFirstRatioComponentGlobalStalkSurjective81 K c i hi⟩

#print axioms originalActualFirstRatioComponentGloballyClosed81
#print axioms originalActualFirstRatioComponentGlobalStalkSurjective81
#print axioms originalActualAllFiveD5ComponentsClosed81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
end
