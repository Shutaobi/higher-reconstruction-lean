import HigherReconstruction.PeifferMarkedFullUnmarkedBKSProjection31
import HigherReconstruction.PeifferMarkedFullSameChoiceCubicHistorical31

/-! The coefficient kernel itself agrees at the same old actual closed
odd word. No concrete residue chart or coefficient linear map is used. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open HHPrimitive HHBarMap HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient FiniteQuotient.Standard ResidueDual ResidueDual.Series
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

theorem literalFullCubic_vacuumKernel31
    (t : (balanced W).Choice) (x y z : W.words.fragment.H0)
    (q : W.piece 1) (hq : W.d q.val = 0)
    (hs : literalRawSignedBKSProjection31 W t x y z q.val) :
    (fullHminus W).symm
        (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W t x y z)) =
      W.words.fragment.projectCycles (actualVacuumCycle W q hq) := by
  refine (markedFullSameChoiceCubic_fullHminus_symm31 W t x y z).trans ?_
  apply Subtype.ext
  change (markedFullSameChoiceMinusGamma31 W t x y z).val =
    W.words.fragment.π (W.out1 q.val)
  exact (markedFullSameChoiceMinusGamma_val31 W t x y z).trans hs.symm

#print axioms literalFullCubic_vacuumKernel31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
