import HigherReconstruction.HHBCMarkedUnary
import Mathlib.LinearAlgebra.Basis.VectorSpace
/-! The elementary marked unit choice of the unary contraction.
Higher strictly unital HPL arrows are not asserted here. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open COS HHBarMap.DGSide
universe u
variable {k : Type u} [Field k] {X Y : AlgebraDG k}
  {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {n : ℤ} (α : V ≃ₗ[k] H X n) (β : W ≃ₗ[k] H Y n)

/-- Prescribing a single literal identity cycle is a linear lifting
problem, provided its specified class is the image of the named basis
unit. This also applies to any individual live diagonal block. -/
theorem marked_section_at (v₀ : V) (hv : v₀ ≠ 0)
    (z₀ : At.cycles X.W X.d n)
    (hz : (At.boundaries X.W X.d n).mkQ z₀ = α v₀) :
    ∃ s : V →ₗ[k] At.cycles X.W X.d n,
      (∀ v, (At.boundaries X.W X.d n).mkQ (s v) = α v) ∧ s v₀ = z₀ := by
  let q := (At.boundaries X.W X.d n).mkQ
  obtain ⟨s,h⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (At.boundaries X.W X.d n).mkQ_surjective)
  let t := s.comp α.toLinearMap
  have e (v : V) : q (t v) = α v := LinearMap.congr_fun h (α v)
  obtain ⟨ell,_,hell⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule k V) →ₗ[k] k) (by simpa using hv : v₀ ∉ (⊥ : Submodule k V)) 1
  refine ⟨t + ell.smulRight (z₀ - t v₀),?_,?_⟩
  · intro v
    change q (t v + ell v • (z₀ - t v₀)) = _
    rw [map_add,map_smul,map_sub,show q z₀ = α v₀ from hz,e,e,sub_self,smul_zero,add_zero]
  · change t v₀ + ell v₀ • (z₀ - t v₀) = z₀
    rw [hell,one_smul,add_sub_cancel]

theorem marked_down_exists :
    ∃ p : Y.T →ₗ[k] W, ∀ z : At.cycles Y.W Y.d n,
      p z.val = β.symm ((At.boundaries Y.W Y.d n).mkQ z) := by
  obtain ⟨p,hp⟩ := (β.symm.toLinearMap.comp (At.boundaries Y.W Y.d n).mkQ).exists_extend
  exact ⟨p,LinearMap.congr_fun hp⟩

theorem marked_choices_at (v₀ : V) (hv : v₀ ≠ 0)
    (z₀ : At.cycles X.W X.d n)
    (hz : (At.boundaries X.W X.d n).mkQ z₀ = α v₀) :
    ∃ P : MarkedUnary α β, P.up v₀ = z₀ := by
  obtain ⟨s,hs,hz₀⟩ := marked_section_at α v₀ hv z₀ hz
  obtain ⟨p,hp⟩ := marked_down_exists β
  exact ⟨⟨s,p,hs,hp⟩,hz₀⟩

#print axioms marked_section_at
#print axioms marked_down_exists
#print axioms marked_choices_at
end HigherReconstruction.HHPrimitive.Anchor
end
