import HigherReconstruction.DiagonalBRTVNativePerfectConeQuasi31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeInverse31

/-! From the actual double ordinary localization to the actual word H⁰
category. Inversion is supplied by the explicit p·epsilon·i formula on
the literal perfect cone. This is not yet full faithfulness, a comparison
with the untruncated singular Yoneda category, or a derived dg equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "Kₚ" => nativePerfectK31 R

theorem wordHZeroChain_inverts_perfectCone31 :
    (perfectCone31 R).IsInvertedBy (wordHZeroChainFunctor31 k Kₚ) := by
  intro A B f hf
  exact nativeConeForwardClass31_isIso k Kₚ (ofChain (A:=A) (B:=B) f).val
    (ofChain (A:=A) (B:=B) f).property hf

theorem wordHZeroChain_inverts_quasi31 :
    (quasiIso R).IsInvertedBy (wordHZeroChainFunctor31 k Kₚ) := by
  intro A B f hf
  exact wordHZeroChain_inverts_perfectCone31 k f (quasiIso_le_perfectCone31 R f hf)

def wordImageAfterAc31 : FirstDerived R ⥤ WordHZeroObj31 k Kₚ :=
  qAcLift (wordHZeroChainFunctor31 k Kₚ) (wordHZeroChain_inverts_quasi31 k)

theorem wordImageAfterAc_fac31 :
    qAc R ⋙ wordImageAfterAc31 k = wordHZeroChainFunctor31 k Kₚ :=
  qAc_lift_fac (wordHZeroChainFunctor31 k Kₚ) (wordHZeroChain_inverts_quasi31 k)

theorem wordImageAfterAc_inverts_perfectCone31 :
    (perfectCone31 R).IsInvertedBy (qAc R ⋙ wordImageAfterAc31 k) := by
  rw [wordImageAfterAc_fac31]
  exact wordHZeroChain_inverts_perfectCone31 k

def wordImageAfterPerf31 : SecondDerived31 R ⥤ WordHZeroObj31 k Kₚ :=
  qPerfLift31 (wordImageAfterAc31 k) (wordImageAfterAc_inverts_perfectCone31 k)

theorem wordImageAfterPerf_map_native31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (wordImageAfterPerf31 k).map ((qPerf31 R).map ((qAc R).map f)) =
      (wordHZeroChainFunctor31 k Kₚ).map f :=
  (qPerf_lift_map31 (wordImageAfterAc31 k) (wordImageAfterAc_inverts_perfectCone31 k)
    ((qAc R).map f)).trans
    (qAc_lift_map (wordHZeroChainFunctor31 k Kₚ) (wordHZeroChain_inverts_quasi31 k) f)

section Selected
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

theorem wordImageAfterPerf_selected31 (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    (wordImageAfterPerf31 k).map ((qPerf31 R).map (selectedAc s h hb)) =
      selectedWordHZero31 k Kₚ s h hb :=
  (wordImageAfterPerf_map_native31 k (selectedArrow s h hb)).trans
    (wordHZeroChain_selected31 k Kₚ s h hb)
end Selected

#print axioms wordHZeroChain_inverts_perfectCone31
#print axioms wordHZeroChain_inverts_quasi31
#print axioms wordImageAfterAc_inverts_perfectCone31
#print axioms wordImageAfterPerf_map_native31
#print axioms wordImageAfterPerf_selected31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
