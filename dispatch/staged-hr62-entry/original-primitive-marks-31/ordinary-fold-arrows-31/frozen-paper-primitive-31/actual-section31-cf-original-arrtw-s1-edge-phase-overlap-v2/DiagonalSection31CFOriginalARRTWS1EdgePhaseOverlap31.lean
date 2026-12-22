import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseContinuous31
import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorInwardDense31

/-! An exact single S₁ chart installation consumer. The caller supplies
the actual local ARRTW chart into the verified all-subset closure,
with its strict labelled open representatives in the original gauge.
Continuity ONLY on the closed relative sector suffices for the
published phase side; no ambient smoothness of that closure is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWS1_edgePhase_overlap31
    (G : Graph (b+1) n) (e : Slot (b+1) n)
    (O : Set (Chart ℝ (b+1) n)) (hO : IsOpen O) (normal : Slot (b+1) n)
    (κ : Chart ℝ (b+1) n → cf31ARRTWOpenEllipsoidClosure31 (b+1) n)
    (hκ : ContinuousOn κ (O ∩ cf31A8CornerSector {normal}))
    (U : (↥(O ∩ cf31A8CornerStrict {normal} : Set (Chart ℝ (b+1) n))) → CFConfPlus31 ℝ (b+1) n)
    (hopen : ∀ y : (↥(O ∩ cf31A8CornerStrict {normal} : Set (Chart ℝ (b+1) n))),
      (κ y.val).val = cf31ARRTWOpenEllipsoid31 (U y))
    (f : Chart ℝ (b+1) n → Chart ℝ (b+1) n)
    (frame : ∀ y : (↥(O ∩ cf31A8CornerStrict {normal} : Set (Chart ℝ (b+1) n))),
      f y.val = (cfNormalizeAffine31 (U y)).val)
    (Θ : Chart ℝ (b+1) n → ℝ × ℝ)
    (hΘ : ContDiffOn ℝ 1 Θ O)
    (hread : ∀ y : (↥(O ∩ cf31A8CornerStrict {normal} : Set (Chart ℝ (b+1) n))),
      Θ y.val = cf31PrintedEdgePhase G (f y.val) e) :
    Set.EqOn Θ (fun y => cf31ARRTWEdgePhase31 G e (κ y).val) (O ∩ cf31A8CornerSector {normal}) := by
  let E : Set (Chart ℝ (b+1) n) := O ∩ cf31A8CornerSector {normal}
  let D : Set (Chart ℝ (b+1) n) := O ∩ cf31A8CornerStrict {normal}
  let F : Chart ℝ (b+1) n → ℝ × ℝ := fun y => cf31ARRTWEdgePhase31 G e (κ y).val
  have hF : ContinuousOn F E :=
    ((cf31ARRTWEdgePhase_productContinuous31 G e).comp continuous_subtype_val).comp_continuousOn hκ
  have sub : D ⊆ E := fun _ hy => ⟨hy.1,cf31A8CornerStrict_subset_sector {normal} hy.2⟩
  have h : Set.EqOn Θ F D := by
    intro y hy
    change Θ y = cf31ARRTWEdgePhase31 G e (κ y).val
    rw [hopen ⟨y,hy⟩]
    exact (hread ⟨y,hy⟩).trans ((congrArg (fun v => cf31PrintedEdgePhase G v e)
      (frame ⟨y,hy⟩)).trans (cf31ARRTWEdgePhase_openChart31 G e (U ⟨y,hy⟩)).symm)
  exact h.of_subset_closure
    (hΘ.continuousOn.mono Set.inter_subset_left) hF sub
    (cf31A8CornerSector_openPart_subset_closureStrict31 {normal} O hO)

#print axioms cf31ARRTWS1_edgePhase_overlap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
