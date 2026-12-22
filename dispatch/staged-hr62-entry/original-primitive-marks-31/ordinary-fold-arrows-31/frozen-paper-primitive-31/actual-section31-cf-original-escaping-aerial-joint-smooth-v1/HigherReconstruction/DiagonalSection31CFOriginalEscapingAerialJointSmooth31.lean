import HigherReconstruction.DiagonalSection31CFOriginalUpperEyelidAmbientSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalEscapingAerialCollar31

/-! Jointly in the outer chart and opened cluster height, not merely
for a selected vertical line: the actual single-moving-label
forgetting phase has the same extension in the target-at-i chart.
Positive inward height stays positive under this re-normalization. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index
variable {b m s l : ℕ}

private theorem cf31Collar_aerialCoords_smooth (i : Fin (b+1)) :
    ContDiff ℝ ⊤
      (fun z : ℝ × Chart ℝ b (l+1) => aerial z.2 i) := by
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ j =>
    exact ((contDiff_apply ℝ ℝ (.inl (j,false) : Slot b (l+1))).comp contDiff_snd).prodMk
      ((contDiff_apply ℝ ℝ (.inl (j,true) : Slot b (l+1))).comp contDiff_snd)

theorem cf31EscapingAerialSource_jointSmooth (C : Index m s l)
    (x : OpenChart ℝ b (l+1)) (i : Fin (b+1)) (η : ℝ) :
    ContDiffAt ℝ ⊤
      (fun z : ℝ × Chart ℝ b (l+1) => C.cf31EscapingAerialSource z.2 i z.1) (η,x.val) := by
  let V := ℝ × Chart ℝ b (l+1)
  have hq : ContDiff ℝ ⊤ (fun z : V => aerial z.2 i) := cf31Collar_aerialCoords_smooth i
  have h₁ : ContDiff ℝ ⊤ (fun z : V => (aerial z.2 i).1) := contDiff_fst.comp hq
  have h₂ : ContDiff ℝ ⊤ (fun z : V => (aerial z.2 i).2) := contDiff_snd.comp hq
  have h₀ : ContDiff ℝ ⊤ (fun z : V => z.2 (.inr C.mark)) :=
    (contDiff_apply ℝ ℝ (.inr C.mark : Slot b (l+1))).comp contDiff_snd
  have hn : (aerial x.val i).2 ≠ 0 := (x.property.1 i).ne'
  exact (((h₀.sub h₁).contDiffAt).div h₂.contDiffAt hn).prodMk (contDiff_fst.contDiffAt.div h₂.contDiffAt hn)

theorem cf31EscapingAerialSource_height (C : Index m s l)
    (x : OpenChart ℝ b (l+1)) (i : Fin (b+1)) (η : ℝ) :
    0 < (C.cf31EscapingAerialSource x.val i η).2 ↔ 0 < η := by
  change 0 < η / (aerial x.val i).2 ↔ 0 < η
  have h := x.property.1 i
  constructor
  · intro hη
    simpa only [zero_mul] using (lt_div_iff₀ h).mp hη
  · exact fun hη => div_pos hη h

/-- The literal phase formula in cf31EscapingAerial_sameForgetPhase,
on a full real neighborhood of the boundary of the original collar. -/
theorem cf31EscapingAerialPhase_jointSmoothAtFace (C : Index m s l)
    (x : OpenChart ℝ b (l+1)) (i : Fin (b+1)) :
    ContDiffAt ℝ ⊤
      (fun z : ℝ × Chart ℝ b (l+1) =>
        cf31HarmonicPairPhase (C.cf31EscapingAerialSource z.2 i z.1) ((0:ℝ),1))
      (0,x.val) := by
  have hv : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => cf31HarmonicPairPhase q ((0:ℝ),1))
      (C.cf31EscapingAerialSource x.val i 0) := by
    rw [C.cf31EscapingAerialSource_at_zero]
    exact cf31UpperEyelid_ambientContDiffAt _
  exact hv.comp (0,x.val) (C.cf31EscapingAerialSource_jointSmooth x i 0)

theorem cf31EscapingAerialPhase_atFace (C : Index m s l)
    (x : Chart ℝ b (l+1)) (i : Fin (b+1)) :
    cf31HarmonicPairPhase (C.cf31EscapingAerialSource x i 0) ((0:ℝ),1) = (1,0) := by
  rw [C.cf31EscapingAerialSource_at_zero]
  exact cf31UpperEyelid_harmonicPhase _

#print axioms cf31EscapingAerialSource_jointSmooth
#print axioms cf31EscapingAerialSource_height
#print axioms cf31EscapingAerialPhase_jointSmoothAtFace
#print axioms cf31EscapingAerialPhase_atFace
end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
