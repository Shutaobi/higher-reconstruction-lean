import HROriginalKMIndependentOldRawTwoBaseChanges
import HROriginalKMOriginalRawGraphGlobalClosed
import HROriginalKMOriginalRawClosureEveryClosed

/-! The independently glued original thirty-two chart scheme is a
literal closed graph, with the fixed original dense marking. Its
closed topological embedding and stalk surjectivity are proved from
its own native chart pullbacks, rather than transported from the
five-plus-one model. The closure universal property fixes the same
ambient and dense mark using the checked original comparison. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOldClosureVerified
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMClosedOverTargetCover HROriginalKMActualRawAffineGraphClosed
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawClosureUniversal HROriginalKMOriginalRawClosureMono
open HROriginalKMRawAllExactPullbacks HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

def independentOldRaw_directClosureData :
    Data (literalOriginalAmbientOpenCover K) (independentOldRawInAmbient K) where
  localSource a := originalRawFrameClosureSpec K a.1 a.2
  intoSource a := independentOldRawChartIncl K a
  intoTarget a := originalRawFrameClosureInclusion K a.1 a.2
  chart_pullback a := independentOldRawChart_cartesian K a

theorem independentOldRaw_direct_closed :
    Topology.IsClosedEmbedding (independentOldRawInAmbient K).base :=
  (independentOldRaw_directClosureData K).global_closed
    (fun a => actualRawGraphInclusion_closed K a.1 a.2)

theorem independentOldRaw_direct_stalk_surj (x : independentOldRawScheme K) :
    Function.Surjective ((independentOldRawInAmbient K).stalkMap x).hom :=
  (independentOldRaw_directClosureData K).global_stalk_surj
    (fun a => actualRawGraphInclusion_stalk_surj K a.1 a.2) x

theorem independentOldRaw_actual_closure_universal {Z : Scheme.{u}} {j : Z ⟶ literalOriginalRawAmbient K}
    (C : Candidate K j) (v : NativeOriginalDenseScheme K ⟶ Z)
    (hv : v ≫ j = independentOldRawDense K ≫ independentOldRawInAmbient K) :
    ∃! h : independentOldRawScheme K ⟶ Z,
      h ≫ j = independentOldRawInAmbient K ∧ independentOldRawDense K ≫ h = v := by
  let ε := nativeToIndependentOldRawIso K
  letI : Mono j := originalRawClosureCandidate_mono K C
  have hw := hv.trans (independentOldRawDense_same_ambient K)
  let h := originalRawClosureCompare C v hw
  have he : ε.hom ≫ independentOldRawInAmbient K = originalRawGraphToGluedAmbient K :=
    nativeToIndependentOldRawIso_ambient K
  have hd : originalSixDenseLanding K ≫ ε.hom = independentOldRawDense K :=
    nativeToIndependentOldRawIso_dense K
  have ha : ε.inv ≫ h ≫ j = independentOldRawInAmbient K := by
    rw [originalRawClosureCompare_ambient, ← he, Iso.inv_hom_id_assoc]
  refine ⟨ε.inv ≫ h, ⟨?_, ?_⟩, ?_⟩
  · simpa only [Category.assoc] using ha
  · rw [← hd, Category.assoc, Iso.hom_inv_id_assoc]
    exact originalRawClosureCompare_dense C v hw
  · intro k hk
    apply (cancel_mono j).mp
    simpa only [Category.assoc] using hk.1.trans ha.symm

#print axioms independentOldRaw_directClosureData
#print axioms independentOldRaw_direct_closed
#print axioms independentOldRaw_direct_stalk_surj
#print axioms independentOldRaw_actual_closure_universal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOldClosureVerified
