import HigherReconstruction.GZLiteralZeroTheorem

/-! The zero cohomology of the original pseudocompact Λ endpoint is
literally Λ via its canonical coefficient chart, not an abstract
algebra with a chosen degree-zero isomorphism. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Ordinary Unbounded Joint
open scoped Classical
universe u
variable {k R Λ : Type u} [Field k]
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HAdjoin.Data k Λ)
abbrev originalLambdaPC := (Canonical.start R X).space.data.pc

theorem originalLambdaBd_zero : (whole (originalLambdaPC R X)).Bd 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, _, _, h⟩ := hz
  change z.val - (originalLambdaPC R X).d y ∈ (⊥ : Submodule k _) at h
  rw [(start_single R X).d_zero y, sub_zero, Submodule.mem_bot] at h
  exact (Submodule.mem_bot k).mpr (Subtype.ext h)

def originalLambdaCycleRead : (whole (originalLambdaPC R X)).Z 0 →ₗ[k] Λ :=
  (Canonical.presentation R X).E.symm.toLinearMap.comp ((whole (originalLambdaPC R X)).Z 0).subtype

theorem originalLambdaCycleRead_apply (z : (whole (originalLambdaPC R X)).Z 0) :
    originalLambdaCycleRead R X z = (Canonical.presentation R X).E.symm z.val := rfl

theorem originalLambdaCycleRead_inj : Function.Injective (originalLambdaCycleRead R X) := by
  intro a b h
  apply Subtype.ext
  rw [originalLambdaCycleRead_apply R X, originalLambdaCycleRead_apply R X] at h
  exact (Canonical.presentation R X).E.symm.injective h

def originalLambdaCycleWrite (a : Λ) : (whole (originalLambdaPC R X)).Z 0 := by
  let z := (Canonical.presentation R X).E a
  have hd : (originalLambdaPC R X).d z = 0 := (start_single R X).d_zero z
  exact ⟨z, (Canonical.presentation R X).grade a, Submodule.mem_top,
    (Submodule.mem_bot k).mpr hd⟩

theorem originalLambdaCycleWrite_read (a : Λ) :
    originalLambdaCycleRead R X (originalLambdaCycleWrite R X a) = a := by
  rw [originalLambdaCycleRead_apply R X]
  exact (Canonical.presentation R X).E.symm_apply_apply a

def originalLambdaCycleEquiv : (whole (originalLambdaPC R X)).Z 0 ≃ₗ[k] Λ :=
  LinearEquiv.ofBijective (originalLambdaCycleRead R X)
    ⟨originalLambdaCycleRead_inj R X, fun a =>
      ⟨originalLambdaCycleWrite R X a, originalLambdaCycleWrite_read R X a⟩⟩

#print axioms originalLambdaBd_zero
#print axioms originalLambdaCycleEquiv
#print axioms originalLambdaCycleWrite_read
end HigherReconstruction.PCDual.GZ.Literal
end
