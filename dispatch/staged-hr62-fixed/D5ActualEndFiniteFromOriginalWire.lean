import D5ActualArcEndGeneratorRead
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Transport finiteness over the actual old wire to the actual
arc surface. We span with the images of one old finite generating
family, so no finiteness over the usually much smaller Cartan base
and no separate finite-dimensionality of a chart are required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B O W D Γ E : Type u} [CommRing B] [CommRing O] [CommRing W] [CommRing D]
    [Ring Γ] [Ring E] [Algebra B O] [Algebra B Γ] [Algebra W Γ]
    [Algebra O E] [Algebra D E] [Module.Finite W Γ]

theorem nativeActualEndTensor_finite_of_originalWire
    (F : O ⊗[B] Γ ≃ₐ[O] E) (f : W →+* D) (d : O →+* D)
    (wire : ∀ w, F ((1 : O) ⊗ₜ[B] algebraMap W Γ w) = algebraMap D E (f w))
    (disk : ∀ a, algebraMap O E a = algebraMap D E (d a)) :
    Module.Finite D E := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R:=W) (M:=Γ)
  let w (i : Fin n) : E := F ((1 : O) ⊗ₜ[B] v i)
  let S := Submodule.span D (Set.range w)
  have start (x : Γ) : F ((1 : O) ⊗ₜ[B] x) ∈ S := by
    have hx : x ∈ Submodule.span W (Set.range v) := by rw [hv]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ => F ((1 : O) ⊗ₜ[B] x) ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self i)
    · rw [TensorProduct.tmul_zero, map_zero]
      exact S.zero_mem
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add, map_add]
      exact S.add_mem hx hy
    · intro a x _ hx
      rw [nativeActualEndTensor_one_tmul_wire_smul F f wire]
      exact S.smul_mem _ hx
  have top : S = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z, rfl⟩ := F.surjective y
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact S.zero_mem
    | add x y hx hy =>
      rw [map_add]
      exact S.add_mem hx hy
    | tmul a x =>
      rw [nativeActualEndTensor_tmul_disk_smul F d disk]
      exact S.smul_mem _ (start x)
  exact ⟨top ▸ Submodule.fg_span (Set.finite_range w)⟩

#print axioms nativeActualEndTensor_finite_of_originalWire
end HigherReconstruction.D5ActualAffine
end
