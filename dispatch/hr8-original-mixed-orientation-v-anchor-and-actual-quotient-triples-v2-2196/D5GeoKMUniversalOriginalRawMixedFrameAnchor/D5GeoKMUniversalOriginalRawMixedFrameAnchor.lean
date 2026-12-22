import D5GeoKMUniversalOriginalRawMixedFrameDenseKernel
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! Use the canonical v frame with the same residual marking as the
anchor for an actual mixed first-ratio overlap. On v/v the literal
transition is just the residual switch; a leg to the v reference does
not change its residual marking. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u

def rawProjectiveVReference (a : RawOriginalProjectiveFrame) : RawOriginalProjectiveFrame :=
  ⟨true, a.residual⟩

theorem rawProjectiveVReference_diff_empty (a : RawOriginalProjectiveFrame) :
    originalVFrameDiff a.residual (rawProjectiveVReference a).residual = ∅ := by
  ext j
  change j ∈ originalVFrameDiff a.residual a.residual ↔ j ∈ (∅ : Finset (Fin 4))
  rw [originalVFrameDiff_mem]
  simp only [ne_eq, not_true_eq_false, Finset.notMem_empty]

theorem rawProjectiveVReference_diff_subset (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    originalVFrameDiff a.residual (rawProjectiveVReference a).residual ⊆ J := by
  rw [rawProjectiveVReference_diff_empty]
  exact Finset.empty_subset J

variable (K : Type u) [Field K]

theorem actualRawProjectiveFrameTransition_vv (f g : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameTransition K ⟨true, f⟩ ⟨true, g⟩ J =
      actualRawMixedResidual K J (originalVFrameDiff f g) := by
  change (RingHom.id (ActualRawMixedFrameAmbient K J)).comp
    (actualRawMixedResidual K J (originalVFrameDiff f g)) =
    actualRawMixedResidual K J (originalVFrameDiff f g)
  exact RingHom.id_comp _

variable [CharZero K]

def actualRawProjectiveFrameDense (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* OldVDenseU K :=
  (actualRawMixedVFrameDense K a.residual J).comp
    (actualRawProjectiveFrameTransition K a (rawProjectiveVReference a) J)

#print axioms rawProjectiveVReference_diff_subset
#print axioms actualRawProjectiveFrameTransition_vv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
