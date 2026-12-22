import HigherReconstruction.DiagonalBRTVSelectedCommonCohWordRead31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31

/-! Read the actual common alpha and its inverse directly in the
standard H⁰ category of the verified all-word native dg Table. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries CategoryTheory
open PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def selectedCohCommonToNativeStandard31 (hF : F ≠ 0) :
    selectedCohCommon31 s h hb ⥤ Table.OriginalHZeroObj31 (nativeWordTable31 k (nativePerfectK31 R)) :=
  selectedCohCommonToNative31 s h hb hF ⋙ wordImageAfterPerf31 k ⋙
    nativeWordStandardHZeroFunctor31 k (nativePerfectK31 R)

theorem selectedCohCommonToNativeStandard_hom31 (hF : F ≠ 0) :
    (selectedCohCommonToNativeStandard31 s h hb hF).map (oneExactIso31 (selectedCohAlpha31 s h hb)).hom =
      nativeWordStandardHZeroEquiv31 k (nativePerfectK31 R)
        (object (s.cokernel (point hb))) (object (Coh.residue R))
        (selectedWordHZero31 k (nativePerfectK31 R) s h hb) := by
  let hc := selectedNativeCone31_perfect_actual k s h hb hF
  have hn : (selectedCohCommonToNative31 s h hb hF).map (oneExactIso31 (selectedCohAlpha31 s h hb)).hom =
      (selectedCommonPerfIso31 k s h hb hc).hom :=
    (oneExactLift_map31 (selectedCohAlpha31 s h hb) (selectedCohNative31 R)
      (selectedCohNative_inverts31 s h hb hF) (selectedCohAlpha31 s h hb)).trans
      (selectedCommonPerfIso31_hom k s h hb hc).symm
  exact congrArg (nativeWordStandardHZeroEquiv31 k (nativePerfectK31 R)
    (object (s.cokernel (point hb))) (object (Coh.residue R)))
    ((congrArg (fun z => (wordImageAfterPerf31 k).map z) hn).trans
      (selectedCommonPerfIso31_native_hom k s h hb hc))

theorem selectedCohCommonToNativeStandard_inv31 (hF : F ≠ 0) :
    (selectedCohCommonToNativeStandard31 s h hb hF).map (oneExactIso31 (selectedCohAlpha31 s h hb)).inv =
      nativeWordStandardHZeroEquiv31 k (nativePerfectK31 R)
        (object (Coh.residue R)) (object (s.cokernel (point hb)))
        (nativeConeInverseClass31 k (nativePerfectK31 R)
          (ordinary (s.comparison h hb)).val (ordinary (s.comparison h hb)).property
          (selectedNativeCone31_perfect_actual k s h hb hF)) :=
  congrArg (nativeWordStandardHZeroEquiv31 k (nativePerfectK31 R)
    (object (Coh.residue R)) (object (s.cokernel (point hb))))
    (selectedCommonCoh_wordInv_explicit31 s h hb hF)

#print axioms selectedCohCommonToNativeStandard31
#print axioms selectedCohCommonToNativeStandard_hom31
#print axioms selectedCohCommonToNativeStandard_inv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
