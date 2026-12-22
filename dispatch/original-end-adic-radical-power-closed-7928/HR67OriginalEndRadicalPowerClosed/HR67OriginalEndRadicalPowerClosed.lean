import HigherReconstruction.GZEndAugmented

/-! Closedness of the actual radical powers in the original End.
The topology is the one of the same supplied split augmented End.
No comparison of maps from a completed path product is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.GZ.AdicRadical
open scoped Classical

universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

local notation "Λ" => (Module.End R (R × M))

include D in
theorem originalEndRadicalPower_isClosed_adic (n : ℕ) :
    @IsClosed Λ (PCTensor.adicBasis (maximalIdeal R) Λ).topology
      (((radical Λ)^n : Ideal Λ) : Set Λ) := by
  rw [D.topology_eq]
  letI : TopologicalSpace Λ := (radBasis R Λ).topology
  apply isOpen_compl_iff.mp
  change ∀ x ∈ (((radical Λ)^n : Ideal Λ) : Set Λ)ᶜ,
    ∃ m : ℕ, ∀ y, y - x ∈ (radBasis R Λ).atLevel m →
      y ∈ (((radical Λ)^n : Ideal Λ) : Set Λ)ᶜ
  intro x hx
  refine ⟨n, ?_⟩
  intro y hyx
  change y - x ∈ (radical Λ)^n at hyx
  change x ∉ (radical Λ)^n at hx
  change y ∉ (radical Λ)^n
  intro hy
  apply hx
  have h := Submodule.sub_mem ((radical Λ)^n) hy hyx
  simpa only [sub_sub_cancel] using h

#print axioms originalEndRadicalPower_isClosed_adic
end HigherReconstruction.FiniteQuotient.Recognition
end
