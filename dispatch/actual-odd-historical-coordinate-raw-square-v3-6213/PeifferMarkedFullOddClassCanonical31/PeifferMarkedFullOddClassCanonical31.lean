import HigherReconstruction.PeifferMarkedFullOddClassCanonicalAtRaw31

/-! Pass the exact historical compatibility from actual raw cut cycles
to every coefficient in the same original kernel. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

theorem markedFullOddKernelCycle_class_fullHminus31
    (m : LinearMap.ker (balanced W).bd) :
    markedFullCycleClass31 W (-1) (markedFullOddKernelCycle31 W m) = fullHminus W m := by
  obtain ⟨x, hx⟩ := markedFullOddCutKernel_surjective31 W m
  have h := markedFullOddKernelCycle_class_fullHminus_atRaw31 W x
  simpa only [hx] using h

#print axioms markedFullOddKernelCycle_class_fullHminus31
end HigherReconstruction.PeifferBar.Adjoined
