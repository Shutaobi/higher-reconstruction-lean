import HigherReconstruction.DiagonalBRTVOriginalMarkedKoszulComparison31
import HigherReconstruction.DiagonalBRTVSelectedCommonCohLocalization31

/-! The given original ordinary natural comparison extends over the
entire genuine common localization of the selected arrow. This does
not construct the missing full target G or a new mark. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian MvPowerSeries CategoryTheory
open PointRecovery PointRecovery.Morita BoundedCoh BoundedQuotient
universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (S : Singularity k R)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
variable (pv : Koszul s S) (params : Parameters k I) (hF : F ≠ 0)
variable (G : nativeKoszulSecondDerived31 s ⥤ OriginalTableHZero31 S.model)
variable (η : originalCohToKoszulSecond31 s ⋙ G ≅ OriginalCohCat31.projectionFunctor31 S)
set_option maxRecDepth 4700

def originalProjectionKoszul_commonNatIso31 :
    (selectedCohCommonToNative31 s h hb hF ⋙ nativeKoszulAfterPerf31 s ⋙ G) ≅
      selectedCohCommonToOriginal31 s h hb S pv params hF := by
  let α := selectedCohAlpha31 s h hb
  let W := oneExactDenominators31 α
  let Q := oneExactQ31 α
  let B := selectedCohNative31 R
  let K := nativeKoszulAfterPerf31 s
  let F₁ := originalCohToKoszulSecond31 s ⋙ G
  let F₂ := OriginalCohCat31.projectionFunctor31 S
  let J₁ := selectedCohCommonToNative31 s h hb hF ⋙ K ⋙ G
  let J₂ := selectedCohCommonToOriginal31 s h hb S pv params hF
  have eB : Q ⋙ selectedCohCommonToNative31 s h hb hF = B :=
    Localization.Construction.fac B
      (oneExactInverts31 α B (selectedCohNative_inverts31 s h hb hF))
  have e₁ : Q ⋙ J₁ = F₁ :=
    congrArg (fun E : OriginalCohCat31 R ⥤ SecondDerived31 R => E ⋙ K ⋙ G) eB
  have e₂ : Q ⋙ J₂ = F₂ :=
    Localization.Construction.fac F₂ (oneExactInverts31 α F₂
      (selectedCohOriginal_inverts31 s h hb S pv params hF))
  letI : Localization.Lifting Q W F₁ J₁ := ⟨eqToIso e₁⟩
  letI : Localization.Lifting Q W F₂ J₂ := ⟨eqToIso e₂⟩
  exact Localization.liftNatIso Q W F₁ F₂ J₁ J₂ η

#print axioms originalProjectionKoszul_commonNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
