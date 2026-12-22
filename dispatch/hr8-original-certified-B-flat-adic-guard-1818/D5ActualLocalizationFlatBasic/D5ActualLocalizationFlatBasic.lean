import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! The small flatness facts needed for the actual localized K–M
charts, using only the frozen libraries already present. The proofs
use localization of an included submodule and tensor associativity.

Compare mathlib v4.24's Flat/Localization and Flat/Stability (Junyan Xu
and Christian Merten, Apache 2.0) for the standard arguments. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
open LinearMap TensorProduct

theorem actualLocalizationRing_flat
    (R L : Type*) [CommSemiring R] [CommSemiring L] [Algebra R L]
    (p : Submonoid R) [IsLocalization p L] : Module.Flat R L := by
  apply Module.Flat.iff_lTensor_injectiveₛ.mpr
  intro P _ _ N
  let r := LinearMap.range N.subtype
  have loc := (r.isLocalizedModule L p (TensorProduct.mk R L P 1)).isBaseChange p L
  let e := (LinearEquiv.ofInjective N.subtype Subtype.val_injective).lTensor L |>.trans
    (loc.equiv.restrictScalars R)
  have face : N.subtype.lTensor L = (Submodule.subtype _).comp e.toLinearMap := by
    ext
    change _ = (loc.equiv _).1
    simp [loc.equiv_tmul, TensorProduct.smul_tmul']
  rw [face, LinearMap.coe_comp]
  exact Subtype.val_injective.comp e.injective

theorem actualFlat_through_algebra
    (B R N : Type*) [CommSemiring B] [CommSemiring R] [Algebra B R]
    [AddCommMonoid N] [Module B N] [Module R N] [IsScalarTower B R N]
    [Module.Flat B R] [Module.Flat R N] : Module.Flat B N := by
  apply Module.Flat.iff_lTensor_injectiveₛ.mpr
  intro P _ _ W
  rw [← AlgebraTensorModule.coe_lTensor (A := R),
    ← EquivLike.injective_comp (AlgebraTensorModule.cancelBaseChange B R R _ _),
    ← LinearEquiv.coe_coe, ← LinearMap.coe_comp, AlgebraTensorModule.lTensor_comp_cancelBaseChange,
    LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.comp_injective]
  refine Module.Flat.lTensor_preserves_injective_linearMap _ ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

#print axioms actualLocalizationRing_flat
#print axioms actualFlat_through_algebra
end HigherReconstruction.D5ActualAffine
end
