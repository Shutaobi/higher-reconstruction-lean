import HigherReconstruction.PeifferMarkedFullOddClassCanonical31
import HigherReconstruction.PeifferMarkedFullSameChoiceCubicClass31

/-! Compare the actual degree-zero cubic to the original chosen Peiffer
representative, using the frozen coordinate for H^-1 of the full quotient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

theorem markedFullSameChoiceCubic_fullHminus31 (a b t : W.words.fragment.H0) :
    markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W c a b t) =
      fullHminus W (markedFullSameChoiceMinusGamma31 W c a b t) :=
  (markedFullSameChoiceCubic_class31 W c a b t).trans
    (markedFullOddKernelCycle_class_fullHminus31 W _)

theorem markedFullSameChoiceCubic_fullHminus_symm31 (a b t : W.words.fragment.H0) :
    (fullHminus W).symm
      (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W c a b t)) =
        markedFullSameChoiceMinusGamma31 W c a b t :=
  (congrArg (fun z => (fullHminus W).symm z)
    (markedFullSameChoiceCubic_fullHminus31 W c a b t)).trans
      ((fullHminus W).symm_apply_apply _)

#print axioms markedFullSameChoiceCubic_fullHminus31
#print axioms markedFullSameChoiceCubic_fullHminus_symm31
end HigherReconstruction.PeifferBar.Adjoined
