import HigherReconstruction.HRMarkedCFRealFaceLabels31

/-! The literal inverse of the original consecutive-ground
contraction retains the actual marked position and compares all
outside ground indices to it. This includes an empty real block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

def cfRealExactGroundOutside31 (j : {j : Fin m // j ∉ F.grounds}) :
    Fin (m-F.grounds.card+1) := (cfRealFaceOuterGroundEquiv31 F).symm (some j)

def cfRealExactGroundMark31 : Fin (m-F.grounds.card+1) :=
  (cfRealFaceOuterGroundEquiv31 F).symm none

theorem cfRealExactGroundMark_rank31 : (cfRealExactGroundMark31 F).val = F.before :=
  (cfRealFaceOuter_mark31 F _).mp ((cfRealFaceOuterGroundEquiv31 F).apply_symm_apply none)

theorem cfRealExactGroundOutside_rank31 (j : {j : Fin m // j ∉ F.grounds}) :
    let i := cfRealExactGroundOutside31 F j
    i.val ≠ F.before ∧
      j.val.val = if i.val < F.before then i.val else i.val + F.grounds.card - 1 := by
  let i := cfRealExactGroundOutside31 F j
  have hp : cfRealFaceOuterGroundEquiv31 F i = some j :=
    (cfRealFaceOuterGroundEquiv31 F).apply_symm_apply (some j)
  have hq : cfOuterGround31 F.prefix_bound i = some ((cfOutsideGroundChange31 F).symm j) := by
    apply (Equiv.optionCongr (cfOutsideGroundChange31 F)).injective
    change cfRealFaceOuterGroundEquiv31 F i =
      some ((cfOutsideGroundChange31 F) ((cfOutsideGroundChange31 F).symm j))
    rw [Equiv.apply_symm_apply]
    exact hp
  exact cfOuterGround_someValue31 F.prefix_bound i _ hq

theorem cfRealExactGroundOutside_before31 (j : {j : Fin m // j ∉ F.grounds}) :
    cfRealExactGroundOutside31 F j < cfRealExactGroundMark31 F ↔ j.val.val < F.before := by
  change (cfRealExactGroundOutside31 F j).val < (cfRealExactGroundMark31 F).val ↔ j.val.val < F.before
  rw [cfRealExactGroundMark_rank31]
  have h := cfRealExactGroundOutside_rank31 F j
  dsimp only at h
  split_ifs at h <;> omega

theorem cfRealExactGroundOutside_after31 (j : {j : Fin m // j ∉ F.grounds}) :
    cfRealExactGroundMark31 F < cfRealExactGroundOutside31 F j ↔ F.before+F.grounds.card ≤ j.val.val := by
  change (cfRealExactGroundMark31 F).val < (cfRealExactGroundOutside31 F j).val ↔
    F.before+F.grounds.card ≤ j.val.val
  rw [cfRealExactGroundMark_rank31]
  have h := cfRealExactGroundOutside_rank31 F j
  dsimp only at h
  split_ifs at h <;> omega

theorem cfRealExactGroundOutside_order31 : StrictMono (cfRealExactGroundOutside31 F) := by
  intro a b hab
  have ha : cfRealFaceOuterGroundEquiv31 F (cfRealExactGroundOutside31 F a) = some a :=
    (cfRealFaceOuterGroundEquiv31 F).apply_symm_apply (some a)
  have hb : cfRealFaceOuterGroundEquiv31 F (cfRealExactGroundOutside31 F b) = some b :=
    (cfRealFaceOuterGroundEquiv31 F).apply_symm_apply (some b)
  rcases lt_trichotomy (cfRealExactGroundOutside31 F a) (cfRealExactGroundOutside31 F b) with hi|he|hr
  · exact hi
  · rw [he,hb,Option.some.injEq] at ha
    exact (lt_irrefl a (ha ▸ hab)).elim
  · exact (not_lt_of_ge (le_of_lt (cfRealFaceOuter_order31 F hr hb ha)) hab).elim

#print axioms cfRealExactGroundOutside_before31
#print axioms cfRealExactGroundOutside_after31
#print axioms cfRealExactGroundOutside_order31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
