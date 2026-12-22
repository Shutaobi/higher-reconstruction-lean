import HigherReconstruction.DiagonalBRTVSelectedCommonCohLocalization31

/-! The formal inverse of the single original Coh arrow has the exact
native word value p·epsilon·i; its old H⁰ image is the actual inverse
of the original projected alpha. This is only a common ordinary span. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries CategoryTheory
open PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem selectedCommonCoh_wordInv_explicit31 (hF : F ≠ 0) :
    (wordImageAfterPerf31 k).map
        ((selectedCohCommonToNative31 s h hb hF).map
          (oneExactIso31 (selectedCohAlpha31 s h hb)).inv) =
      nativeConeInverseClass31 k (nativePerfectK31 R)
        (A:=object (s.cokernel (point hb))) (B:=object (Coh.residue R))
        (ordinary (s.comparison h hb)).val (ordinary (s.comparison h hb)).property
        (selectedNativeCone31_perfect_actual k s h hb hF) :=
  (congrArg (fun t => (wordImageAfterPerf31 k).map t)
    (selectedCohCommonToNative_inv31 s h hb hF)).trans
    (selectedCommonPerfIso31_native_inv_explicit k s h hb
      (selectedNativeCone31_perfect_actual k s h hb hF))

theorem selectedCommonCoh_originalHom31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) :
    (selectedCohCommonToOriginal31 s h hb S pv params hF).map
      (oneExactIso31 (selectedCohAlpha31 s h hb)).hom =
      S.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb) :=
  oneExactLift_map31 (selectedCohAlpha31 s h hb) (OriginalCohCat31.projectionFunctor31 S)
    (selectedCohOriginal_inverts31 s h hb S pv params hF) (selectedCohAlpha31 s h hb)

#print axioms selectedCommonCoh_wordInv_explicit31
#print axioms selectedCommonCoh_originalHom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
