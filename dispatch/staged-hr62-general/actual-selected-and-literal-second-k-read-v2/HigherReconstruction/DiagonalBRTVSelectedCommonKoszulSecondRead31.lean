import HigherReconstruction.DiagonalBRTVSelectedKoszulSecond31
import HigherReconstruction.DiagonalBRTVSelectedCommonCohScalarPerfRead31

/-! Actual common selected arrow and inverse in the second K quotient.
No functor to old S from the entire second quotient is inferred. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries CategoryTheory PointRecovery
open BoundedCoh BoundedQuotient
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
variable (hF : F ≠ 0)
set_option maxRecDepth 4600

def selectedCommonToKoszulSecond31 :
    selectedCohCommon31 s h hb ⥤ Fibre.nativeKoszulSecondDerived31 s :=
  selectedCohCommonToNative31 s h hb hF ⋙ s.nativeKoszulAfterPerf31

theorem selectedCommonToKoszulSecond_forward31 (a : Affine F) :
    (selectedCommonToKoszulSecond31 s h hb hF).map (oneExactIso31 (selectedCohAlpha31 s h hb)).hom =
      (s.qKoszulPerf31).map (s.selectedKoszulFoldQIso31 hb a).hom ≫
        (s.qKoszulPerf31).map ((KoszulBounded31.q31 F).map (s.selectedKoszulEntryStrict31 h hb)) := by
  change (s.nativeKoszulAfterPerf31).map ((selectedCohCommonToNative31 s h hb hF).map
      ((oneExactQ31 (selectedCohAlpha31 s h hb)).map (selectedCohAlpha31 s h hb))) = _
  rw [selectedCommonCoh_nativeOrdinaryPerf31 s h hb hF]
  exact s.selectedKoszulAfterPerf31 h hb a

theorem selectedCommonToKoszulSecond_inverse31 :
    (selectedCommonToKoszulSecond31 s h hb hF).map (oneExactIso31 (selectedCohAlpha31 s h hb)).inv =
      (s.nativeKoszulAfterPerf31).map
        (selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)).inv :=
  congrArg (fun z => (s.nativeKoszulAfterPerf31).map z) (selectedCohCommonToNative_inv31 s h hb hF)

#print axioms selectedCommonToKoszulSecond31
#print axioms selectedCommonToKoszulSecond_forward31
#print axioms selectedCommonToKoszulSecond_inverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
