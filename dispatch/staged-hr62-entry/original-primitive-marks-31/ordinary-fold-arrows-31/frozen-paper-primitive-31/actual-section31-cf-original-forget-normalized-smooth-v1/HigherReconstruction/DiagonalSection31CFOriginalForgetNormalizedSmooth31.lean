import HigherReconstruction.DiagonalSection31CFOriginalForgetNormalizedCoordinates31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the original labelled forgetting maps on the actual
normalized interiors.  Each denominator is the positive height of the
original edge source.  This statement does not extend a map to a face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

private theorem cf31ForgetAerialCoord_contDiff (i : Fin (b+1)) :
    ContDiff ℝ ⊤ (fun x : Chart ℝ b m => aerial x i) := by
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ j =>
    exact (contDiff_apply ℝ ℝ (.inl (j,false) : Slot b m)).prodMk
      (contDiff_apply ℝ ℝ (.inl (j,true) : Slot b m))

theorem cf31ForgetAerialAmbient_contDiffAt (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (x : OpenChart ℝ b m) :
    ContDiffAt ℝ ⊤ (cf31ForgetAerialAmbient G e j) x.val := by
  have h₀ : ContDiffAt ℝ ⊤ (fun y : Chart ℝ b m => aerial y (G.src e)) x.val :=
    (cf31ForgetAerialCoord_contDiff (m:=m) (G.src e)).contDiffAt
  have h₁ : ContDiffAt ℝ ⊤ (fun y : Chart ℝ b m => aerial y j) x.val :=
    (cf31ForgetAerialCoord_contDiff (m:=m) j).contDiffAt
  have h₀x : ContDiffAt ℝ ⊤ (fun y => (aerial y (G.src e)).1) x.val :=
    contDiff_fst.contDiffAt.comp x.val h₀
  have h₀y : ContDiffAt ℝ ⊤ (fun y => (aerial y (G.src e)).2) x.val :=
    contDiff_snd.contDiffAt.comp x.val h₀
  have h₁x : ContDiffAt ℝ ⊤ (fun y => (aerial y j).1) x.val :=
    contDiff_fst.contDiffAt.comp x.val h₁
  have h₁y : ContDiffAt ℝ ⊤ (fun y => (aerial y j).2) x.val :=
    contDiff_snd.contDiffAt.comp x.val h₁
  have hp : (aerial x.val (G.src e)).2 ≠ 0 := ne_of_gt (x.property.1 (G.src e))
  apply contDiffAt_pi.mpr
  intro c
  rcases c with ⟨i,t⟩ | i
  · cases t
    · exact (h₁x.sub h₀x).div h₀y hp
    · exact h₁y.div h₀y hp
  · exact Fin.elim0 i

theorem cf31ForgetGroundAmbient_contDiffAt (G : Graph b m) (e : Slot b m)
    (j : Fin m) (x : OpenChart ℝ b m) :
    ContDiffAt ℝ ⊤ (cf31ForgetGroundAmbient G e j) x.val := by
  have h₀ : ContDiffAt ℝ ⊤ (fun y : Chart ℝ b m => aerial y (G.src e)) x.val :=
    (cf31ForgetAerialCoord_contDiff (m:=m) (G.src e)).contDiffAt
  have h₀x : ContDiffAt ℝ ⊤ (fun y => (aerial y (G.src e)).1) x.val :=
    contDiff_fst.contDiffAt.comp x.val h₀
  have h₀y : ContDiffAt ℝ ⊤ (fun y => (aerial y (G.src e)).2) x.val :=
    contDiff_snd.contDiffAt.comp x.val h₀
  have hj : ContDiffAt ℝ ⊤ (fun y : Chart ℝ b m => y (.inr j)) x.val :=
    (contDiff_apply ℝ ℝ (.inr j : Slot b m)).contDiffAt
  have hp : (aerial x.val (G.src e)).2 ≠ 0 := ne_of_gt (x.property.1 (G.src e))
  apply contDiffAt_pi.mpr
  intro c
  rcases c with ⟨i,_⟩ | i
  · exact Fin.elim0 i
  · exact (hj.sub h₀x).div h₀y hp

#print axioms cf31ForgetAerialAmbient_contDiffAt
#print axioms cf31ForgetGroundAmbient_contDiffAt
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
