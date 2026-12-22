import HigherReconstruction.PeifferMarkedFullSameChoiceF2Boundary31

/-! Equality of original degree-minus-one classes, not equality of lifts. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

theorem markedFullOddClass_eq_iff_projection31
    (x y : MarkedFullCycle31 W (-1)) :
    markedFullCycleClass31 W (-1) x = markedFullCycleClass31 W (-1) y ↔
      W.words.fragment.π (W.out1 x.val) = W.words.fragment.π (W.out1 y.val) := by
  have hsub :
      markedFullCycleClass31 W (-1) x = markedFullCycleClass31 W (-1) y ↔
        markedFullCycleClass31 W (-1) (x-y) = 0 := by
    rw [map_sub, sub_eq_zero]
  refine hsub.trans ((markedFullOddClassZero_iff_projection31 W (x-y)).trans ?_)
  change W.words.fragment.π (W.out1 (x.val-y.val)) = 0 ↔
    W.words.fragment.π (W.out1 x.val) = W.words.fragment.π (W.out1 y.val)
  rw [map_sub, map_sub, sub_eq_zero]

/-- The old, already fixed odd word lift restricted to the genuine kernel. -/
def markedFullOddKernelCycle31 (z : LinearMap.ker (balanced W).bd) :
    MarkedFullCycle31 W (-1) := by
  refine ⟨(markedFullChoiceOddWordLift31 W z.val).val,
    ⟨(markedFullChoiceOddWordLift31 W z.val).property, ?_⟩⟩
  have hz : W.words.fragment.bd z.val = 0 :=
    LinearMap.mem_ker.mp z.property
  change (full W).d (markedFullChoiceOddWordLift31 W z.val).val = 0
  rw [markedFullChoiceOddWordLift_d31, hz, map_zero]

theorem markedFullOddKernelCycle_project31 (z : LinearMap.ker (balanced W).bd) :
    W.words.fragment.π (W.out1 (markedFullOddKernelCycle31 W z).val) = z.val :=
  markedFullChoiceOddWordLift_project31 W z.val

#print axioms markedFullOddClass_eq_iff_projection31
#print axioms markedFullOddKernelCycle31
#print axioms markedFullOddKernelCycle_project31
end HigherReconstruction.PeifferBar.Adjoined
