import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeGroundPhase31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoOneEdgeFactor31
import Mathlib.Tactic.Ring

/-! The two surviving A.5 restrictions use one and the same literal
C⁺₁,₁ phase on the source label 0 and its retained/contracted target.
The ground-pair face is read in the actual whole factor; the
aerial--ground face is read in the selected native three-label factor.
No square root of the vanishing collision scale is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace

def cf31COneTwoFactorChart31 (χ : ℝ) : OpenChart ℝ 0 1 := by
  have uniqueSlot (i : Fin (0 + 1)) : i = (0 : Fin (0 + 1)) := by
    apply Fin.ext
    have hi := i.isLt
    change i.val < 1 at hi
    change i.val = 0
    omega
  refine ⟨fun _ => χ,⟨?_,?_,?_⟩⟩
  · intro i
    have ei : i = (0:Fin 1) := uniqueSlot i
    rw [ei]
    exact zero_lt_one
  · intro i j _
    exact (uniqueSlot i).trans (uniqueSlot j).symm
  · intro i j h
    exact ((ne_of_lt h) ((uniqueSlot i).trans (uniqueSlot j).symm)).elim

private theorem cf31COneTwoFactorGapPhase31 (u v : ℝ) (hv : 0 < v) :
    cf31COneTwoHarmonicGround31 u v =
      cf31PrintedEdgePhase cf31COneTwoOneEdgeGraph31
        (cf31COneTwoFactorChart31 (-u/v)).val cf31COneTwoFactorSlot31 := by
  let U : ℝ × ℝ := (u/v,1)
  let V : ℝ × ℝ := (u/v,-1)
  have hU : 0 < radius U := by
    change 0 < (u/v)*(u/v)+1*1
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos zero_lt_one zero_lt_one)
  have hV : 0 < radius V := by
    change 0 < (u/v)*(u/v)+(-1)*(-1)
    have ep : (-1:ℝ)*(-1) = 1 := by ring
    rw [ep]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) zero_lt_one
  have eu : (u,v) = v • U := by
    apply Prod.ext
    · change u = v*(u/v)
      exact ((mul_comm v (u/v)).trans (div_mul_cancel₀ u hv.ne')).symm
    · exact (mul_one v).symm
  have ev : (u,-v) = v • V := by
    apply Prod.ext
    · change u = v*(u/v)
      exact ((mul_comm v (u/v)).trans (div_mul_cancel₀ u hv.ne')).symm
    · change -v = v*(-1)
      ring
  rw [cf31COneTwoOneEdgeFactor_phase31]
  change cf31COneTwoHarmonicGround31 u v = cf31HarmonicPairPhase (0,1) (-u/v,0)
  have ep₁ : ((0,1)-(-u/v,0) : ℝ × ℝ) = U := by
    apply Prod.ext
    · change (0:ℝ)-(-u/v)=u/v
      rw [zero_sub,neg_div,neg_neg]
    · exact sub_zero _
  have ep₂ : (bar (0,1)-(-u/v,0) : ℝ × ℝ) = V := by
    apply Prod.ext
    · change (0:ℝ)-(-u/v)=u/v
      rw [zero_sub,neg_div,neg_neg]
    · exact sub_zero _
  unfold cf31COneTwoHarmonicGround31 cf31HarmonicPairPhase
  calc
    _ = cf31PhaseMul (cf31UnitPhase (v • U)) (bar (cf31UnitPhase (v • V))) :=
      congrArg₂ (fun a b => cf31PhaseMul (cf31UnitPhase a) (bar (cf31UnitPhase b))) eu ev
    _ = cf31PhaseMul (cf31UnitPhase U) (bar (cf31UnitPhase V)) := by
      rw [cf31UnitPhase_pos_smul v hv U hU,cf31UnitPhase_pos_smul v hv V hV]
    _ = _ := by rw [ep₁,ep₂]

theorem cf31COneTwoGroundPair_sameFactorPhase31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hD : cf31COneTwoParentD31 w.val = 0) (hH : 0 < cf31COneTwoParentH31 w.val) :
    cf31ARRTWEdgePhase31 G e w.val =
      cf31PrintedEdgePhase cf31COneTwoOneEdgeGraph31
        (cf31COneTwoFactorChart31 (-(cf31COneTwoParentX31 w.val)/cf31COneTwoParentH31 w.val)).val
        cf31COneTwoFactorSlot31 := by
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  have ed : cf31COneTwoParentDelta31 j X D = X := by
    unfold cf31COneTwoParentDelta31
    change X-cf31COneTwoGroundSide31 j * D/2 = X
    have ez : D=0 := hD
    rw [ez,mul_zero,zero_div,sub_zero]
  have hR : 0 < cf31COneTwoParentDelta31 j X D * cf31COneTwoParentDelta31 j X D + H*H := by
    rw [ed]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg X) (mul_pos hH hH)
  have hp := cf31COneTwoWholeGroundEdge_read31 G e j hj w hR
  change cf31ARRTWEdgePhase31 G e w.val =
    cf31COneTwoHarmonicGround31 (cf31COneTwoParentDelta31 j X D) H at hp
  rw [ed] at hp
  exact hp.trans (cf31COneTwoFactorGapPhase31 X H hH)

theorem cf31COneTwoAerialGround_sameFactorPhase31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hv : 0 < (cf31COneTwoTripleDirection31 j w.val).2) :
    let p := cf31COneTwoTripleDirection31 j w.val
    cf31ARRTWEdgePhase31 G e w.val =
      cf31PrintedEdgePhase cf31COneTwoOneEdgeGraph31
        (cf31COneTwoFactorChart31 (-p.1/p.2)).val cf31COneTwoFactorSlot31 := by
  intro p
  exact (cf31COneTwoTripleGroundEdge_read31 G e j hj w).trans
    (cf31COneTwoFactorGapPhase31 p.1 p.2 hv)

#print axioms cf31COneTwoGroundPair_sameFactorPhase31
#print axioms cf31COneTwoAerialGround_sameFactorPhase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
