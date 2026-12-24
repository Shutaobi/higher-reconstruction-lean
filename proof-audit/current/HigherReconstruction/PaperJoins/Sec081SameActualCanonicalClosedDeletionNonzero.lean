import HigherReconstruction.PaperJoins.Sec081NonprojectiveActualSameModuleHasNonzeroDeletedClosedFibre
import HigherReconstruction.PaperJoins.Sec081OriginalClosedFibreCharactersFromActualSameCentralTensor
import HigherReconstruction.PaperJoins.Sec081OriginalGammaRankOneMarkAndFiniteFromSameOppositeMcKayEnd

/-! Use the canonical deletion of the actual free projector in the actual
completed End fibre. Nontriviality is derived from the same nonprojective
module, not supplied by another chosen contraction algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.D5ActualAffine
open IsLocalRing
open Moment Moment.Transfer Moment.Transfer.Extending
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {R D N : Type u} [CommRing R] [IsLocalRing R] [Ring D] [Algebra R D]
  [AddCommGroup N] [Module R N]

private theorem nativeScalarIdealMapsLinear81 {M M' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (f : M→ₗ[R]M') {x : M}
    (hx : x∈maximalIdeal R • (⊤ : Submodule R M)) :
    f x∈maximalIdeal R • (⊤ : Submodule R M') := by
  refine Submodule.smul_induction_on (p:=fun y => f y∈maximalIdeal R • (⊤ : Submodule R M')) hx ?_ ?_
  · intro r hr y _
    rw [f.map_smul]
    exact Submodule.smul_mem_smul hr (show f y∈(⊤ : Submodule R M') from trivial)
  · intro x y hx hy
    rw [f.map_add]
    exact Submodule.add_mem _ hx hy

private theorem nativeMarkedEndEquivScalarKernel81 (φ : D≃ₐ[R]Module.End R N)
    (a : Module.End R N) :
    Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D) (φ.symm a)=0 ↔
      a∈maximalIdeal R • (⊤ : Submodule R (Module.End R N)) := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change φ.symm a∈maximalIdeal R • (⊤ : Submodule R D) ↔ _
  constructor
  · intro h
    exact (φ.apply_symm_apply a) ▸ nativeScalarIdealMapsLinear81 φ.toLinearMap h
  · exact nativeScalarIdealMapsLinear81 φ.symm.toLinearMap

theorem nativeSameActualCompletedCanonicalDeletionNonzero81
    {K : Type u} [Field K] [Algebra K D] [Module.Finite R D]
    (E : D) (idem : E*E=E) (φ : D≃ₐ[R]Module.End R N)
    (l : N→ₗ[R]R) (v : N)
    (mark : φ E=originalMarkedRankOneOp81 l v)
    (nonprojective : ¬ Module.Projective R N) :
    Nontrivial (DeleteAt (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D) E)) := by
  let J := originalAlgebraClosedScalarIdeal81 R D
  let F := NativeSameCompletedClosedFibre81 R D
  let p := Ideal.Quotient.mk J
  let q := (out K (p E) : F→ₐ[K]DeleteAt (p E))
  let inc : R→ₗ[R]N :=
    { toFun := fun r => r • v
      map_add' := fun a b => add_smul _ _ _
      map_smul' := fun r s => by change (r*s) • v=r • (s • v); exact mul_smul _ _ _ }
  let π := p.comp φ.symm.toRingEquiv.toRingHom
  have onto : Function.Surjective π := Ideal.Quotient.mk_surjective.comp φ.symm.surjective
  have ker (a : Module.End R N) :
      π a=0 ↔ a∈maximalIdeal R • (⊤ : Submodule R (Module.End R N)) :=
    nativeMarkedEndEquivScalarKernel81 φ a
  have rank : inc.comp l=φ E := mark.symm
  have markread : π (inc.comp l)=p E := by
    change p (φ.symm (inc.comp l))=p E
    rw [rank,φ.symm_apply_apply]
  have ide : p E*p E=p E := (map_mul p E E).symm.trans (congrArg p idem)
  have cut : HigherReconstruction.BalancedModel.QuotientBy q (π (inc.comp l)) := by
    rw [markread]
    exact canonical K ide
  letI : Module.Finite R (Module.End R N) := Module.Finite.of_surjective φ.toLinearMap φ.surjective
  exact originalNonprojectiveModuleHasNonzeroActualClosedDeletion81 inc l π onto ker q cut nonprojective

#print axioms nativeSameActualCompletedCanonicalDeletionNonzero81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
