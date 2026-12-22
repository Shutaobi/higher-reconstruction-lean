import D5GeoKMUniversalOriginalRawMixedFrameActualQuotCocycle

/-! The genuine original raw quotient frame changes are mutual inverse
ring maps, not merely commuting arrows. On the first-ratio common
open both directions come from the same original 2×16 cocycle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

private theorem rawProjectiveFrameDiff_symm (f g : Fin 4 → Bool) :
    originalVFrameDiff f g = originalVFrameDiff g f := by
  ext j
  rw [originalVFrameDiff_mem f g j, originalVFrameDiff_mem g f j]
  exact ne_comm

private theorem actualRawProjectiveFrameTransition_refl (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameTransition K a a J = RingHom.id (ActualRawMixedFrameAmbient K J) := by
  let R := FirstRawProjectiveReciprocal K
  let α := firstRawProjectiveFlip K
  let L := originalVFrameDiff a.residual a.residual
  have h : decide (a.firstV ≠ a.firstV) = decide (true ≠ true) := by simp
  change mixedRawToggle R α J L (decide (a.firstV ≠ a.firstV)) = RingHom.id (ActualRawMixedFrameAmbient K J)
  rw [h]
  exact actualRawProjectiveFrameTransition_vv_reference K a.residual J

variable [CharZero K]

theorem actualRawProjectiveFrameCutTransition_refl (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (ha : originalVFrameDiff a.residual a.residual ⊆ J) :
    actualRawProjectiveFrameCutTransition K a a J ha = RingHom.id (ActualRawProjectiveFrameCut K a J) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change actualRawProjectiveFrameCutTransition K a a J ha
      (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K a J) x) =
    ActualGraphCut.cutRead (actualRawProjectiveFrameDense K a J) x
  rw [actualRawProjectiveFrameCutTransition_mk, actualRawProjectiveFrameTransition_refl]
  rfl

def actualRawProjectiveFrameCutEquiv (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    ActualRawProjectiveFrameCut K a J ≃+* ActualRawProjectiveFrameCut K b J := by
  let av := rawProjectiveVReference a
  let bv := rawProjectiveVReference b
  have haa : originalVFrameDiff a.residual a.residual ⊆ J :=
    show originalVFrameDiff a.residual av.residual ⊆ J from rawProjectiveVReference_diff_subset a J
  have hbb : originalVFrameDiff b.residual b.residual ⊆ J :=
    show originalVFrameDiff b.residual bv.residual ⊆ J from rawProjectiveVReference_diff_subset b J
  have hba : originalVFrameDiff b.residual a.residual ⊆ J :=
    rawProjectiveFrameDiff_symm a.residual b.residual ▸ hab
  let F := actualRawProjectiveFrameCutTransition K a b J hab
  let G := actualRawProjectiveFrameCutTransition K b a J hba
  have hFG : F.comp G = RingHom.id (ActualRawProjectiveFrameCut K b J) :=
    (actualRawProjectiveFrameCut_cocycle K b a b J hba hab hbb).trans (actualRawProjectiveFrameCutTransition_refl K b J hbb)
  have hGF : G.comp F = RingHom.id (ActualRawProjectiveFrameCut K a J) :=
    (actualRawProjectiveFrameCut_cocycle K a b a J hab hba haa).trans (actualRawProjectiveFrameCutTransition_refl K a J haa)
  exact RingEquiv.ofRingHom F G hFG hGF

theorem actualRawProjectiveFrameCutEquiv_toRingHom (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    (actualRawProjectiveFrameCutEquiv K a b J hab).toRingHom = actualRawProjectiveFrameCutTransition K a b J hab := rfl

#print axioms actualRawProjectiveFrameCutTransition_refl
#print axioms actualRawProjectiveFrameCutEquiv_toRingHom

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
