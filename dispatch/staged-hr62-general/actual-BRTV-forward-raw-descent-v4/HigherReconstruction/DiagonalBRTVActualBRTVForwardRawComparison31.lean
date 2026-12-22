import HigherReconstruction.DiagonalBRTVActualSYBRTVForwardComparison31
import HigherReconstruction.DiagonalBRTVNativeDoubleLocalizationNatIso31

/-! The exact BRTV forward-comparison cut on the genuine ordinary
bounded chain maps. A named same-model comparison must give both
the object components and the precise square on every such arrow.
The two actual native localizations then extend it, without a global
inverse to K restriction or a comparison only on chosen object labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

variable (ψ : actualSYBRTVInverseDGRoute31 k F R)
variable {H : ActualBRTVForwardFoldFunctor31 k s}

abbrev actualBRTVForwardRawSource31 :=
  (qAc R ⋙ qPerf31 R) ⋙ ((actualSYReferenceSecondFunctor31 k (R:=R)) ⋙ ψ.originalHZeroEquiv31.functor)

abbrev actualBRTVForwardRawTarget31 (H : ActualBRTVForwardFoldFunctor31 k s) :=
  (qAc R ⋙ qPerf31 R) ⋙ (s.nativeKoszulAfterPerf31 ⋙ H)

structure ActualBRTVForwardRawComponents31 where
  atObj (A : BoundedCoh R) : (actualBRTVForwardRawSource31 k ψ).obj A ≅
    (actualBRTVForwardRawTarget31 k s H).obj A
  on_arrow {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualBRTVForwardRawSource31 k ψ).map f ≫ (atObj B).hom =
      (atObj A).hom ≫ (actualBRTVForwardRawTarget31 k s H).map f

variable (r : ActualBRTVForwardRawComponents31 k s ψ (H:=H))

def actualBRTVForwardRawComparison31 :
    (actualSYReferenceSecondFunctor31 k (R:=R)) ⋙ ψ.originalHZeroEquiv31.functor ≅ s.nativeKoszulAfterPerf31 ⋙ H :=
  nativeDoubleLocalization_liftNatIso31 _ _ (NatIso.ofComponents r.atObj (fun f => r.on_arrow f))

omit [Fintype I] in
theorem actualBRTVForwardRawComparison_app31 (A : BoundedCoh R) :
    (actualBRTVForwardRawComparison31 k s ψ r).hom.app ((qAc R ⋙ qPerf31 R).obj A) = (r.atObj A).hom :=
  nativeDoubleLocalization_liftNatIso_app31 _ _ _ A

def actualSYBRTVInverseCokerLawFromRawForward31 (a : Affine F)
    (w : ActualBRTVForwardFoldRead31 k s H) :
    actualSYBRTVInverseCokerLaw31 k s a ψ :=
  actualSYBRTVInverseCokerLawFromForward31 k s a ψ w
    (actualBRTVForwardRawComparison31 k s ψ r)

#print axioms actualBRTVForwardRawComparison31
#print axioms actualBRTVForwardRawComparison_app31
#print axioms actualSYBRTVInverseCokerLawFromRawForward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
