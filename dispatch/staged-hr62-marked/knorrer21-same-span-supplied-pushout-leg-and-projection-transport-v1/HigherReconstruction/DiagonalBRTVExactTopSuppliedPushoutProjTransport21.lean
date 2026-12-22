import HigherReconstruction.DiagonalBRTVExactTopPushoutBottomSlice21
import HigherReconstruction.DiagonalBRTVLiteralOtherSuspensionOrdinaryPushout21
import HigherReconstruction.DiagonalModuleCatPushoutOfLinearUMP21
import HigherReconstruction.DiagonalModuleCatSameSpanPushoutLegIso21
import HigherReconstruction.DiagonalBRTVExactTopSuppliedPushoutDesc21

/-! The actual auxiliary quotient and the given genuine
pushout have exactly the same span. Compare their ordinary
last arrows using the same two legs and same iso. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
open CategoryTheory CategoryTheory.Limits

universe u
variable {R A B J S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup S] [Module R S]

theorem exactTop_auxiliaryModuleCatPushout21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i)
      (ModuleCat.ofHom (topPushoutIncl21 top g)) (ModuleCat.ofHom (topPushoutFreeLeg21 top g)) := by
  refine moduleCatIsPushoutOfPointwiseLinearUMP21 g top.i
    (topPushoutIncl21 top g) (topPushoutFreeLeg21 top g) (topPushout_left21 top g) ?_
  intro D l r h
  exact ordinaryPushoutOfExactRows21 top (topPushoutBottomSlice21 top g) g
    (topPushoutFreeLeg21 top g) (topPushout_left21 top g) (topPushout_projOnFreeLeg21 top g) l r h

variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R B ⟶ W} {bW : ModuleCat.of R J ⟶ W}

def exactTop_auxiliaryToSuppliedIso21 (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    ModuleCat.of R (TopPushoutQuotient21 top g) ≅ W :=
  moduleCatSameSpanPushoutIso21 (exactTop_auxiliaryModuleCatPushout21 top g) hW

theorem exactTop_suppliedPushoutProj_compIso21 (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    (exactTop_suppliedPushoutDesc21 top g hW).hom.comp
        (exactTop_auxiliaryToSuppliedIso21 top g hW).hom.hom =
      topPushoutProj21 top g := by
  let aux := topPushoutBottomSlice21 top g
  let e := exactTop_auxiliaryToSuppliedIso21 top g hW
  let pW := (exactTop_suppliedPushoutDesc21 top g hW).hom
  have he := moduleCatSameSpanPushoutIso_pointwise21 (exactTop_auxiliaryModuleCatPushout21 top g) hW
  have hWlegs := exactTop_suppliedPushoutDesc_legs21 top g hW
  have h₁ (y : B) : (pW.comp e.hom.hom) (aux.i y) = 0 := by
    have hy : e.hom.hom (aux.i y) = iW.hom y := he.1 y
    change pW (e.hom.hom (aux.i y)) = 0
    rw [hy]
    exact hWlegs.1 y
  have h₂ (z : J) : (pW.comp e.hom.hom) (topPushoutFreeLeg21 top g z) = top.p z := by
    have hz : e.hom.hom (topPushoutFreeLeg21 top g z) = bW.hom z := he.2.1 z
    change pW (e.hom.hom (topPushoutFreeLeg21 top g z)) = top.p z
    rw [hz]
    exact hWlegs.2 z
  have sq (x : A) : (0 : B →ₗ[R] S) (g x) = top.p (top.i x) := (top.zero x).symm
  obtain ⟨p₀,_,huniq⟩ := ordinaryPushoutOfExactRows21 top aux g
    (topPushoutFreeLeg21 top g) (topPushout_left21 top g) (topPushout_projOnFreeLeg21 top g) 0 top.p sq
  have h₀i (y : B) : topPushoutProj21 top g (aux.i y) = (0 : B →ₗ[R] S) y :=
    topPushout_projOnIncl21 top g y
  exact (huniq (pW.comp e.hom.hom) ⟨h₁,h₂⟩).trans
    (huniq (topPushoutProj21 top g) ⟨h₀i,topPushout_projOnFreeLeg21 top g⟩).symm

#print axioms exactTop_auxiliaryModuleCatPushout21
#print axioms exactTop_auxiliaryToSuppliedIso21
#print axioms exactTop_suppliedPushoutProj_compIso21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
