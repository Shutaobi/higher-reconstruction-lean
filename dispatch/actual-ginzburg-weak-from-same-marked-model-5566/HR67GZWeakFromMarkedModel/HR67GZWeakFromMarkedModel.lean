import HigherReconstruction.GZLiteralZeroTheorem

/-! The actual marked model zigzag supplies concentration off degree zero.
Thus the test for a separately constructed original coefficient arrow is
its degree-zero map on the *same* literal Ginzburg model, not a second
all-degree quasi-isomorphism assumption for that arrow. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Ordinary Unbounded Joint
open scoped Classical
universe u

private def rawModelCohomEquiv {k : Type u} [Field k] {S T : Raw k}
    (p : Raw.Zigzag S T) (n : ℤ) : (whole S.space.pc).H n ≃ₗ[k] (whole T.space.pc).H n := by
  induction p with
  | nil S => exact LinearEquiv.refl _ _
  | fwd _ f ih => exact ih.trans (LinearEquiv.ofBijective ((wholeMap f.f).onH n) (f.quasi n))
  | bwd _ f ih => exact ih.trans (LinearEquiv.ofBijective ((wholeMap f.f).onH n) (f.quasi n)).symm

variable {k I J R Λ : Type u} [Field k] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

theorem CoefficientArrow.quasiIso_of_zero_of_marked_model
    (R) (X : HAdjoin.Data k Λ) {e : I} {E : CoefficientDifferential (k:=k) q}
    (F : CoefficientArrow E e (Canonical.start R X))
    (model : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget (E.differential.pc e)))
    (atZero : Function.Bijective ((wholeMap F.chain).onH 0)) : QuasiIso F.chain := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact atZero
  let P := Raw.forget (Canonical.start R X)
  have hzero (y : (whole P.space.pc).H n) : y = 0 := by
    obtain ⟨z, rfl⟩ := ((whole P.space.pc).Bd n).mkQ_surjective y
    have hz : z = 0 := Subtype.ext ((start_single R X).other hn z.property.1)
    rw [hz, map_zero]
  let Eₙ := rawModelCohomEquiv model n
  constructor
  · intro a b _
    apply Eₙ.symm.injective
    exact (hzero (Eₙ.symm a)).trans (hzero (Eₙ.symm b)).symm
  · intro y
    exact ⟨0, (map_zero ((wholeMap F.chain).onH n)).trans (hzero y).symm⟩

#print axioms CoefficientArrow.quasiIso_of_zero_of_marked_model
end HigherReconstruction.PCDual.GZ.Literal
end
