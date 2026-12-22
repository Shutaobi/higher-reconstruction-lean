import HigherReconstruction.DiagonalBRTVFibreDepthIdealPullback31

/-! Properness of the terminal quotient is a separate condition from weak
regularity. The same witness outside the ambient cut gives its image witness
in the actual hypersurface. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic

universe u v w

theorem depthPart_map_proper_of_equation_tail31 {k : Type u} {I : Type v} {R : Type w}
    [Field k] [CommRing R] [Algebra k R] {F : P k I}
    (s : Fibre k R F) (l : List (P k I))
    (h : ∃ x : P k I, x ∉ Depth.part (l ++ [F]) (P k I)) :
    ∃ y : R, y ∉ Depth.part (l.map s.π) R := by
  obtain ⟨x, hx⟩ := h
  refine ⟨s.π x, ?_⟩
  intro hy
  rw [Depth.scalar] at hx hy
  exact hx ((s.depthIdeal_map_mem_iff31 l x).mp hy)

#print axioms depthPart_map_proper_of_equation_tail31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
