import HigherReconstruction.DiagonalBRTVSYStalkArityOneCore
import HigherReconstruction.DiagonalBRTVSYStalkNegativeTransitionPure
import HigherReconstruction.DiagonalBRTVSYStalkExteriorOneSquare

/-!
# The actual first negative transition square on all cochains

Both differentials and both signed transitions are the literal maps.
No substitute square or stage-identification hypothesis is used.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

/-- The target-parametric arity-one operator recovers the original
stage-one outgoing differential with the same carriers and action. -/
theorem baseline_one :
    ArityOne.baseline k (M:=M) (N:=N) 1 = outgoingOne k (M:=M) (N:=N) := by
  apply LinearMap.ext
  intro g
  refine ArityOne.extTwo k (M:=M) (N:=N) 1 _ _ ?_
  intro r a x
  change ArityOne.baseline k 1 g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
    differential k g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x))
  rw [ArityOne.baseline_pure, differential_pure, StalkStages.acts_one]

/-- At the first nonzero negative transition, the actual outgoing
operator after signed tensor insertion equals the actual positive
tensor insertion after the incoming operator, on every row. -/
theorem first_negative_transition_map :
    (ArityOne.negativeTwo k (M:=M) (N:=N)).comp (negativeShiftOne k (M:=M) (N:=N)) =
      (transition k (M:=M) (N:=N) 1).comp (incomingOne k (M:=M) (N:=N)) := by
  apply LinearMap.ext
  intro g
  change ArityOne.negativeTwo k (negativeShiftOne k g) = transition k 1 (incomingOne k g)
  refine ArityOne.extTwo k (M:=M) (N:=N) 2 _ _ ?_
  intro r a x
  rw [ArityOne.negativeTwo_pure]
  exact first_negative_transition_pure k g r a x

#print axioms baseline_one
#print axioms first_negative_transition_map

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
