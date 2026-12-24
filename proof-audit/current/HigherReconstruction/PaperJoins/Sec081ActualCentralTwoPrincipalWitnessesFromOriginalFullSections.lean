import D5ActualCompletedDyDzWitnessFromOriginal
import HROriginalKMOriginalSixOffAffine
import D5ActualPublishedCompletedCentralSurface

/-! Two literal central principal opens of the same actual contraction. We
base change the already proved original full inverse sections, first through
the checked published-completed isomorphism, then through the literal t=0
Cartesian square. No new chosen inverse chart or central model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HROriginalSixOffAffine HROriginalKMSixArcGlued HROriginalKMSixArcContraction
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlued
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment.Transfer.GeometryMap.Reduction
universe u v
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000

private theorem nativeActualFullPrincipalTransportIso81
    {C : Type u} [Category.{v} C]
    {X Y S W : C} {p : X ⟶ S} {q : Y ⟶ S} {d : W ⟶ S}
    (e : X ≅ Y) (he : e.hom ≫ q = p)
    (s : W ⟶ X) (old : IsPullback s (𝟙 W) p d) :
    IsPullback (s ≫ e.hom) (𝟙 W) q d := by
  have w : (s ≫ e.hom) ≫ q = 𝟙 W ≫ d := by
    rw [Category.assoc,he]
    exact old.w
  refine ⟨⟨w⟩,⟨PullbackCone.IsLimit.mk w (fun t => t.snd) ?_ ?_ ?_⟩⟩
  · intro t
    have sq : (t.fst ≫ e.inv) ≫ p = t.snd ≫ d := by
      calc
        _ = (t.fst ≫ e.inv) ≫ (e.hom ≫ q) := congrArg (fun f => (t.fst ≫ e.inv) ≫ f) he.symm
        _ = ((t.fst ≫ e.inv) ≫ e.hom) ≫ q := (Category.assoc _ _ _).symm
        _ = (t.fst ≫ (e.inv ≫ e.hom)) ≫ q := congrArg (fun f => f ≫ q) (Category.assoc _ _ _)
        _ = t.fst ≫ q := by rw [e.inv_hom_id,Category.comp_id]
        _ = t.snd ≫ d := t.condition
    let z := old.lift (t.fst ≫ e.inv) t.snd sq
    have hz : z ≫ s = t.fst ≫ e.inv := old.lift_fst _ _ _
    have hs : z = t.snd := (Category.comp_id z).symm.trans (old.lift_snd _ _ _)
    change t.snd ≫ (s ≫ e.hom) = t.fst
    calc
      _ = (t.snd ≫ s) ≫ e.hom := (Category.assoc _ _ _).symm
      _ = (z ≫ s) ≫ e.hom := congrArg (fun f => (f ≫ s) ≫ e.hom) hs.symm
      _ = (t.fst ≫ e.inv) ≫ e.hom := congrArg (fun f => f ≫ e.hom) hz
      _ = t.fst ≫ (e.inv ≫ e.hom) := Category.assoc _ _ _
      _ = t.fst := by rw [e.inv_hom_id,Category.comp_id]
  · intro t
    exact Category.comp_id t.snd
  · intro t m _ hm
    exact (Category.comp_id m).symm.trans hm

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2=-1)

theorem originalActualCentralPrincipalWitnessFromOriginalFullSection81
    (a : Surface c)
    (s : Spec (CommRingCat.of (Localization.Away a)) ⟶ originalSixArcGlued K c)
    (old : IsPullback s (𝟙 _) (originalSixArcContraction K c i hi)
      (nativeSpecPrincipalImmersion (CommRingCat.of (Surface c)) a)) :
    Nonempty (NativeActualContractionPrincipalWitness
      (publishedCompletedCentralSurface_toCentral K c i hi)
      ((timeMap c).q (morphism c a))) := by
  obtain ⟨s₂,_,full⟩ := nativeD5Completed_fullSection_on_actual_principal K c i hi a s old
  let e := nativeToPublishedIndependentCompleted K c i hi
  have fullPub := nativeActualFullPrincipalTransportIso81 e
    (nativeToPublishedIndependentCompleted_reads_contraction K c i hi) s₂ full
  obtain ⟨s₀,_,full₀⟩ := nativeActualPullback_fullSection_afterBaseChange
    (publishedCompletedCentralSurface_isPullback K c i hi) (s₂ ≫ e.hom) fullPub
    (nativeActualSpecAwayMap_square (timeMap c).q (morphism c a))
  exact ⟨NativeActualContractionPrincipalWitness.from_fullPullback
    (publishedCompletedCentralSurface_toCentral K c i hi) ((timeMap c).q (morphism c a)) s₀ full₀⟩

theorem originalActualCentralDyPrincipalWitness81 :
    Nonempty (NativeActualContractionPrincipalWitness
      (publishedCompletedCentralSurface_toCentral K c i hi) ((timeMap c).q (Local.dy c))) := by
  rw [← morphism_offSectionDy c]
  exact originalActualCentralPrincipalWitnessFromOriginalFullSection81 K c i hi
    (offSectionDy c) (originalSixArcOffDyLift c i hi) (originalSixArcOffDy_isPullback c i hi)

theorem originalActualCentralDzPrincipalWitness81 :
    Nonempty (NativeActualContractionPrincipalWitness
      (publishedCompletedCentralSurface_toCentral K c i hi) ((timeMap c).q (Local.dz c))) := by
  rw [← morphism_offSectionDz c]
  exact originalActualCentralPrincipalWitnessFromOriginalFullSection81 K c i hi
    (offSectionDz c) (originalSixArcOffDzLift c i hi) (originalSixArcOffDz_isPullback c i hi)

#print axioms originalActualCentralPrincipalWitnessFromOriginalFullSection81
#print axioms originalActualCentralDyPrincipalWitness81
#print axioms originalActualCentralDzPrincipalWitness81
end HigherReconstruction.D5ActualAffine
end
