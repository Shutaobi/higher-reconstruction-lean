import HigherReconstruction.DiagonalBRTVAffine
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Extend from the literal ambient equation multiplication: the given
injective ambient term is divisible by the same F. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
local notation "S" => P k I

theorem actualAmbientEquation_smul_surjective_on_injective31 (a : Affine F)
    (J : ModuleCat.{u} S) (hJ : CategoryTheory.Injective J) :
    Function.Surjective (LinearMap.lsmul S J F) := by
  intro x
  let U := ModuleCat.of S S
  let m : U ⟶ U := ModuleCat.ofHom (X:=U) (Y:=U) (LinearMap.lsmul S S F)
  have hm : Function.Injective m := by
    intro y z h
    change F * (show S from y) = F * (show S from z) at h
    exact a.nonzerodivisor h
  letI : Mono m := (ModuleCat.mono_iff_injective m).mpr hm
  let q : S →ₗ[S] J :=
    { toFun := fun y => y • x
      map_add' := fun y z => add_smul y z x
      map_smul' := fun y z => by
        change (y * z) • x = y • z • x
        exact mul_smul y z x }
  let g : U ⟶ J := ModuleCat.ofHom (X:=U) (Y:=J) q
  obtain ⟨e, he⟩ := hJ.factors g m
  have he₁ := congrArg (fun b : U ⟶ J => b (1 : S)) he
  change e (F * 1) = (1 : S) • x at he₁
  refine ⟨e (1 : S), ?_⟩
  change F • e (1 : S) = x
  calc
    F • e (1 : S) = e (F * 1) := (e.hom.map_smul F (1 : S)).symm
    _ = (1 : S) • x := he₁
    _ = x := one_smul S x

#print axioms actualAmbientEquation_smul_surjective_on_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
