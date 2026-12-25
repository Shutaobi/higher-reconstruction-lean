import HigherReconstruction.PaperJoins.Sec085ActualOwnLHExternalBoothPorts
import HigherReconstruction.PaperJoins.Sec043OriginalFiveCriteria

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
open HigherReconstruction.HHBarMap.DGSide
universe u
set_option autoImplicit false

/-- COS Remark 3.3 / Proposition 3.5 on the identical selected minimal
source; construct the data record from the exact published existential. -/
def SameModelCOS35InputsForPaper85.ofPublishedUnit85
    {k I R : Type u} [Field k] [Ring R] [Algebra k R]
    (E : Model k I R) (m : ∀ i,E.m [i] = 0)
    (h : OriginalZeroIngress.originalCOS35At43 E m) :
    SameModelCOS35InputsForPaper85 E m :=
  Classical.choice (show Nonempty (SameModelCOS35InputsForPaper85 E m) from by
    obtain ⟨U,rho,adj,mate,uq⟩ := h
    exact ⟨⟨U,rho,adj,mate,uq⟩⟩)

#print axioms SameModelCOS35InputsForPaper85.ofPublishedUnit85
end HigherReconstruction.HHPrimitive.COS
end

