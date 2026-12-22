import HigherReconstruction.HR67OriginalRawFullPathCompletedTail
import HigherReconstruction.HR67GZOriginalFullPathAugmentationTopology

/-! Whole-domain continuity of the same original Raw arrow on all
literal coefficient arrays. The source length threshold and the
radical threshold in the original End have the same index. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Aq" => (OriginalFullPathRing k (PCDual.GZ.gamma q))
local notation "Λ" => (Module.End R (R × M))

include D in
theorem originalRawFullPathEndHom_same_level (n : ℕ) (x y : Aq)
    (h : x - y ∈ (originalFullPathAugmentationBasis (k:=k) Γq).atLevel n) :
    originalRawFullPathEndHom E F x - originalRawFullPathEndHom E F y ∈
      (radBasis R Λ).atLevel n := by
  change x - y ∈ (originalFullPathAugmentationIdeal (k:=k) Γq)^n at h
  change originalRawFullPathEndHom E F x - originalRawFullPathEndHom E F y ∈
    (radical Λ)^n
  rw [← map_sub]
  exact originalRawFullPathEndHom_lengthFloor_mem_radical_power D E F n (x - y)
    ((originalFullPathAugmentationIdeal_pow_iff Γq n (x - y)).mp h)

include D in
theorem originalRawFullPathEndHom_continuous_literal_adic :
    @Continuous Aq Λ (Literal.productTopology (k:=k) (q:=Γq))
      (PCTensor.adicBasis (maximalIdeal R) Λ).topology (originalRawFullPathEndHom E F) := by
  rw [← originalFullPathAugmentationBasis_topology (k:=k) Γq, D.topology_eq]
  letI : TopologicalSpace Aq := (originalFullPathAugmentationBasis (k:=k) Γq).topology
  letI : TopologicalSpace Λ := (radBasis R Λ).topology
  let f : Aq →ₐ[k] Λ := originalRawFullPathEndHom E F
  change Continuous f
  rw [continuous_def]
  intro U hU
  change ∀ z ∈ U, ∃ n : ℕ, ∀ z', z' - z ∈ (radBasis R Λ).atLevel n → z' ∈ U at hU
  change ∀ x : Aq, f x ∈ U → ∃ n : ℕ, ∀ y : Aq,
    y - x ∈ (originalFullPathAugmentationBasis (k:=k) Γq).atLevel n → f y ∈ U
  intro x hx
  obtain ⟨n, hn⟩ := hU (f x) hx
  refine ⟨n, ?_⟩
  intro y hy
  exact hn (f y) (originalRawFullPathEndHom_same_level D E F n y x hy)

#print axioms originalRawFullPathEndHom_same_level
#print axioms originalRawFullPathEndHom_continuous_literal_adic
end HigherReconstruction.FiniteQuotient.Recognition
end
