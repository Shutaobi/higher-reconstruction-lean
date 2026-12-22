import HigherReconstruction.NBSplit
import HigherReconstruction.PeifferNodeBasic

/-!
# The single nonfree indecomposable summand has no free line
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open FiniteQuotient FiniteQuotient.Recognition ResidueDual.Node
universe u
variable {R M : Type u} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]

theorem basic (ind : Indecomp R M) (nf : ¬ Module.Free R M) :
    IsEmpty (Corner R M) := by
  refine ⟨fun c => ?_⟩
  let e := Recognition.split c.p (c.j 1) (c.split 1)
  rcases ind.2 R (LinearMap.ker c.p) e with h|h
  · exact zero_ne_one (h.elim 0 1)
  · letI := h
    letI : Module.Free R (LinearMap.ker c.p) := Module.Free.of_subsingleton _ _
    exact nf (Module.Free.of_equiv e.symm)

#print axioms basic
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
