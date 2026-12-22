import HigherReconstruction.DiagonalBRTVExactTopSuppliedPushoutProjTransport21
import HigherReconstruction.DiagonalBRTVCoh

/-! Finiteness of the very supplied pushout vertex, seen from
the same ordinary iso and its auxiliary quotient of B × J.
This does not consume or reprove exactness of the row on W. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory CategoryTheory.Limits
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Slice

universe u
variable {R A B J S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R B]
  [AddCommGroup J] [Module R J] [Module.Finite R J] [AddCommGroup S] [Module R S]
variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R B ⟶ W} {bW : ModuleCat.of R J ⟶ W}

theorem exactTop_suppliedPushoutFinite21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    Module.Finite R (W : Type u) := by
  let e := exactTop_auxiliaryToSuppliedIso21 top g hW
  let K := LinearMap.range (topPushoutRelation21 top g)
  have he := moduleCatSameSpanPushoutIso_pointwise21 (exactTop_auxiliaryModuleCatPushout21 top g) hW
  have hE : Function.Surjective e.hom.hom := fun w => ⟨e.inv.hom w,he.2.2.2.2.2 w⟩
  let hB : Module.Finite R B := inferInstance
  let hJ : Module.Finite R J := inferInstance
  letI : Module.Finite R (B × J) := by
    obtain ⟨S, hSf, hSs⟩ := Submodule.fg_def.mp hB.1
    obtain ⟨T, hTf, hTs⟩ := Submodule.fg_def.mp hJ.1
    refine ⟨Submodule.fg_def.mpr
      ⟨LinearMap.inl R B J '' S ∪ LinearMap.inr R B J '' T,
        (hSf.image (LinearMap.inl R B J)).union (hTf.image (LinearMap.inr R B J)), ?_⟩⟩
    rw [LinearMap.span_inl_union_inr, hSs, hTs, Submodule.prod_top]
  exact Module.Finite.of_surjective (e.hom.hom.comp K.mkQ) (hE.comp K.mkQ_surjective)

def exactTop_suppliedPushoutCoherent21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) : Coh R where
  M := (W : Type u)
  group := inferInstance
  mod := inferInstance
  finite := exactTop_suppliedPushoutFinite21 top g hW

#print axioms exactTop_suppliedPushoutFinite21
#print axioms exactTop_suppliedPushoutCoherent21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
