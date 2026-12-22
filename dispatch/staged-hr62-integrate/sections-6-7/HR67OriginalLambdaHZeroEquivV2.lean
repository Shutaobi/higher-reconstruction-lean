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
private abbrev originalLambdaPC := (Canonical.start R X).space.data.pc

private theorem originalLambdaBd_zero : (whole (originalLambdaPC R X)).Bd 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, _, _, h⟩ := hz
  change z.val - (originalLambdaPC R X).d y ∈ (⊥ : Submodule k _) at h
  rw [(start_single R X).d_zero y, sub_zero, Submodule.mem_bot] at h
  exact Submodule.mem_bot.mpr (Subtype.ext h)

private def originalLambdaCycleRead : (whole (originalLambdaPC R X)).Z 0 →ₗ[k] Λ :=
  (Canonical.presentation R X).E.symm.toLinearMap.comp ((whole (originalLambdaPC R X)).Z 0).subtype

private def originalLambdaHZeroRead : (whole (originalLambdaPC R X)).H 0 →ₗ[k] Λ :=
  ((whole (originalLambdaPC R X)).Bd 0).liftQ (originalLambdaCycleRead R X)
    (by rw [originalLambdaBd_zero R X]; exact bot_le)

def originalLambdaHZeroEquiv : (whole (originalLambdaPC R X)).H 0 ≃ₗ[k] Λ :=
  LinearEquiv.ofBijective (originalLambdaHZeroRead R X) (by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := ((whole (originalLambdaPC R X)).Bd 0).mkQ_surjective x
      obtain ⟨b, rfl⟩ := ((whole (originalLambdaPC R X)).Bd 0).mkQ_surjective y
      have eq : (Canonical.presentation R X).E.symm a.val = (Canonical.presentation R X).E.symm b.val := h
      exact congrArg ((whole (originalLambdaPC R X)).Bd 0).mkQ (Subtype.ext ((Canonical.presentation R X).E.symm.injective eq))
    · intro a
      let z := (Canonical.presentation R X).E a
      have h : (originalLambdaPC R X).d z = 0 := (start_single R X).d_zero z
      let w : (whole (originalLambdaPC R X)).Z 0 := ⟨z, (Canonical.presentation R X).grade a,
        Submodule.mem_top, by simp [whole, h]⟩
      exact ⟨Submodule.Quotient.mk w, (Canonical.presentation R X).E.symm_apply_apply a⟩)

theorem originalLambdaHZeroEquiv_class (z : (whole (originalLambdaPC R X)).Z 0) :
    originalLambdaHZeroEquiv R X (Submodule.Quotient.mk z) =
      (Canonical.presentation R X).E.symm z.val := rfl

#print axioms originalLambdaHZeroEquiv
#print axioms originalLambdaHZeroEquiv_class
end HigherReconstruction.PCDual.GZ.Literal
end
