import HigherReconstruction.DiagonalSection31CFOriginalEscapingAerialJointSmooth31
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The same smooth escaping phase on one real face.  On the actual
tangent curve with height fixed at zero, the differential of the
ambient extension vanishes by the chain rule. This gives a pointwise
row read, not a claim about the ambient normal differential. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index
variable {b m s l : ℕ}

private theorem cf31FaceTangentLine_hasDerivAt
    (x v : Chart ℝ b (l+1)) :
    HasDerivAt (fun t : ℝ => ((0:ℝ),x+t • v)) ((0:ℝ),v) 0 := by
  have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) v
  have hx : HasDerivAt (fun t : ℝ => x+t • v) v 0 :=
    (hasDerivAt_const_add_iff x).mpr h
  exact (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hx

theorem cf31EscapingAerialPhase_fderivAlongFace_zero (C : Index m s l)
    (x : OpenChart ℝ b (l+1)) (i : Fin (b+1)) (v : Chart ℝ b (l+1)) :
    fderiv ℝ
      (fun z : ℝ × Chart ℝ b (l+1) =>
        cf31HarmonicPairPhase (C.cf31EscapingAerialSource z.2 i z.1) ((0:ℝ),1))
      ((0:ℝ),x.val) ((0:ℝ),v) = 0 := by
  let V := ℝ × Chart ℝ b (l+1)
  let F : V → ℝ × ℝ := fun z =>
    cf31HarmonicPairPhase (C.cf31EscapingAerialSource z.2 i z.1) ((0:ℝ),1)
  let g : ℝ → V := fun t => (0,x.val+t • v)
  let x₀ : V := (0,x.val)
  change fderiv ℝ F x₀ (0,v) = 0
  have hf : HasFDerivAt F (fderiv ℝ F x₀) x₀ :=
    ((C.cf31EscapingAerialPhase_jointSmoothAtFace x i).differentiableAt le_top).hasFDerivAt
  have hg : HasDerivAt g ((0:ℝ),v) 0 := cf31FaceTangentLine_hasDerivAt x.val v
  have hx : x₀ = g 0 := by
    change ((0:ℝ),x.val) = (0,x.val+(0:ℝ) • v)
    rw [zero_smul,add_zero]
  have hh : HasDerivAt (F ∘ g) (fderiv ℝ F x₀ (0,v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hf hg hx
  have hface : F ∘ g = (fun _ : ℝ => ((1:ℝ),0)) :=
    funext fun t => C.cf31EscapingAerialPhase_atFace (x.val+t • v) i
  rw [hface] at hh
  exact hh.unique (hasDerivAt_const (0:ℝ) ((1:ℝ),0))

theorem cf31EscapingAerialPhase_tangentCircle_zero (C : Index m s l)
    (x : OpenChart ℝ b (l+1)) (i : Fin (b+1)) (v : Chart ℝ b (l+1)) :
    let F := fun z : ℝ × Chart ℝ b (l+1) =>
      cf31HarmonicPairPhase (C.cf31EscapingAerialSource z.2 i z.1) ((0:ℝ),1)
    cf31CircleForm (F (0,x.val)) (fderiv ℝ F ((0:ℝ),x.val) ((0:ℝ),v)) = 0 := by
  dsimp only
  rw [C.cf31EscapingAerialPhase_fderivAlongFace_zero x i v]
  change _ * (0:ℝ) - _ * (0:ℝ) = 0
  rw [mul_zero,mul_zero,sub_self]

#print axioms cf31EscapingAerialPhase_fderivAlongFace_zero
#print axioms cf31EscapingAerialPhase_tangentCircle_zero
end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
