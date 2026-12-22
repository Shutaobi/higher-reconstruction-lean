import HigherReconstruction.DiagonalGroundContraction

/-! Postcomposition by the actual field-linear contraction gives
acyclic Hom into an acyclic ground target. This supplies the Hom
calculation for a free bar slot; it is not an assertion of projectivity
of the original bar over its enveloping algebra. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.Ground

open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched

universe u v
variable {k : Type u} [Field k]
variable (M N : ModuleR (fieldDGA.{u,v} k).source)

theorem acyclic_maps_into_acyclic_ground (h : Acyclic (N.c ())) : Acyclic (maps M N) := by
  have h₁ : one N ∈ boundaries (maps N N) 0 :=
    (boundary_at (n:=-1) (one N)).mpr ⟨homotopy N,contraction N h⟩
  intro n z hz
  have h₂ := boundary_times (zero_add (n+1)) h₁ hz
  rw [one_times] at h₂
  exact (boundary_at _).mp h₂

theorem actualGroundHom_orthogonal : Orthogonal () M :=
  fun N h => acyclic_maps_into_acyclic_ground M N h

#print axioms acyclic_maps_into_acyclic_ground
#print axioms actualGroundHom_orthogonal
end HigherReconstruction.DiagonalDGA.Ground
