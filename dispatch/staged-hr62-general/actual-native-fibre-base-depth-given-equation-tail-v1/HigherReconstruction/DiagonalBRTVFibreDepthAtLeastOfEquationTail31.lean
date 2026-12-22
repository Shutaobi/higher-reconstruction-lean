import HigherReconstruction.DiagonalBRTVFibreDepthWeakMap31
import HigherReconstruction.DiagonalBRTVFibreDepthPartProperMap31
import HigherReconstruction.FEMove

/-! A supplied ambient regular list with F last cuts by F first. Keep the
same list and the same original π in the regular-sequence depth conclusion.
This lemma does not choose or assert existence of the ambient list. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic

universe u v w

theorem depthAtLeast_of_equation_tail31 {k : Type u} {I : Type v} {R : Type w}
    [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {F : P k I}
    (s : Fibre k R F) (l : List (P k I)) {d : ℕ} (hl : l.length = d)
    (hm : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (P k I))
    (h : Depth.Regular (P k I) (l ++ [F])) : Depth.AtLeast R R d := by
  have hmax :
      Ideal.comap s.π.toRingHom (IsLocalRing.maximalIdeal R) =
        IsLocalRing.maximalIdeal (P k I) :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ s.onto)
  obtain ⟨hw, hz⟩ := h
  refine ⟨l.map s.π, by simpa only [List.length_map] using hl, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    change x ∈ Ideal.comap s.π.toRingHom (IsLocalRing.maximalIdeal R)
    rw [hmax]
    exact hm x hx
  · exact ⟨s.depthWeak_map_of_equation_tail31 l hw,
      s.depthPart_map_proper_of_equation_tail31 l hz⟩

#print axioms depthAtLeast_of_equation_tail31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
