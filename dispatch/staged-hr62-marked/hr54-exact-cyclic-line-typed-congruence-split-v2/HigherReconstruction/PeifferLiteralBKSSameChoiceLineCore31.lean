import HigherReconstruction.PeifferLiteralBKSGeneratedLine31
import HigherReconstruction.ITOrbit

/-! Pass a genuinely identified signed cocycle to the exact represented
line, using the same fixed printed coefficient chart. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
open HHPrimitive HHBarMap HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm
open D5Contact.Formal.Geometry ResidueDual ResidueDual.Series
universe u
attribute [local instance] Series.isLocal Series.isNoetherian

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

theorem literalBKSCyclicLine_of_sameChoice31 (t : (balanced W).Choice)
    (m : P.chart.actions.cycles) (h : m = TwoTerm.minimal (p.coefficient t) t) :
    P.chart.actions.literalGeneratedCycleLine31 m = p.line := by
  let c := (p.coefficient t).cycle t
  have e : m = -c := h
  calc
    _ = P.chart.actions.literalGeneratedCycleLine31 (-c) :=
      congrArg P.chart.actions.literalGeneratedCycleLine31 e
    _ = P.chart.actions.literalGeneratedCycleLine31 c :=
      P.chart.actions.literalGeneratedCycleLine_neg31 c
    _ = _ := (p.change_sections p t t).symm

#print axioms literalBKSCyclicLine_of_sameChoice31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
