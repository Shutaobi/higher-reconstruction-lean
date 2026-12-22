import HigherReconstruction.HR67OriginalRawFullPathEndFiltered
import HigherReconstruction.HR67GZOriginalFullPathAugmentationPowers
import HigherReconstruction.HR67OriginalRawChosenBoundaryValue

/-! Algebraic passage from a whole completed native length tail to
the corresponding power of the same original End radical. The finite
suffix proof of the source augmentation powers is used directly;
no density or closedness argument occurs here. -/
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
theorem originalRawFullPathEndHom_lengthFloor_mem_radical_power (n : ℕ) (x : Aq)
    (hx : OriginalLengthFloor n (show (PCDual.GZ.gamma q).Path → k from x)) :
    originalRawFullPathEndHom E F x ∈ (radical Λ)^n :=
  originalRawFullPathEndHom_preserves_augmentation_powers D E F n x
    ((originalFullPathAugmentationIdeal_pow_iff Γq n x).mpr hx)

include D in
theorem originalRawFullPathEndHom_boundary_sub_completed_tail_mem_radical_cube
    (y : (PCDual.GZ.gamma q).Path → k) (hy : homogeneous (-1) y)
    (x : Aq) (hx : OriginalLengthFloor 3 (show (PCDual.GZ.gamma q).Path → k from x)) :
    originalRawFullPathEndHom E F ((show Aq from E.d y) - x) ∈ (radical Λ)^3 := by
  let f : Aq →ₐ[k] Λ := originalRawFullPathEndHom E F
  let z : Aq := E.d y
  have hz : f z = 0 := originalRawChosenPCBoundaryValue_zero E F y hy
  have ht : f x ∈ (radical Λ)^3 :=
    originalRawFullPathEndHom_lengthFloor_mem_radical_power D E F 3 x hx
  change f (z - x) ∈ (radical Λ)^3
  rw [map_sub, hz, zero_sub]
  exact Submodule.neg_mem _ ht

#print axioms originalRawFullPathEndHom_lengthFloor_mem_radical_power
#print axioms originalRawFullPathEndHom_boundary_sub_completed_tail_mem_radical_cube
end HigherReconstruction.FiniteQuotient.Recognition
end
