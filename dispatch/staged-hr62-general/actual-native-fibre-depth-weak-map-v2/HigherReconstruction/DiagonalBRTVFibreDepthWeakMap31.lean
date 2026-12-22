import HigherReconstruction.DiagonalBRTVFibreDepthIdealPullback31

/-! Weak regularity on the actual quotient, for the image of the very same
ambient list after its first (tail) cut by the defining equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic

universe u v w

theorem depthWeak_map_of_equation_tail31 {k : Type u} {I : Type v} {R : Type w}
    [Field k] [CommRing R] [Algebra k R] {F : P k I}
    (s : Fibre k R F) (l : List (P k I)) :
    Depth.Weak (P k I) (l ++ [F]) → Depth.Weak R (l.map s.π) := by
  induction l with
  | nil =>
      intro _
      trivial
  | cons t l ih =>
      rw [List.map_cons, List.cons_append, Depth.Weak, Depth.Weak]
      intro h
      refine ⟨ih h.1, ?_⟩
      intro y hy
      obtain ⟨x, rfl⟩ := s.onto y
      have hprod : s.π (t * x) ∈ Depth.ideal (l.map s.π) := by
        rw [Depth.scalar (l.map s.π)] at hy
        simpa only [smul_eq_mul, map_mul] using hy
      have hmul : t • x ∈ Depth.part (l ++ [F]) (P k I) := by
        rw [Depth.scalar, smul_eq_mul]
        exact (s.depthIdeal_map_mem_iff31 l (t * x)).mp hprod
      have hx := h.2 x hmul
      rw [Depth.scalar] at hx ⊢
      exact (s.depthIdeal_map_mem_iff31 l x).mpr hx

#print axioms depthWeak_map_of_equation_tail31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
