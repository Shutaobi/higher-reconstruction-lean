import HigherReconstruction.DiagonalBRTVSelectedKoszulPerfInverse31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31

/-! The original selected literal fold arrow is an actual isomorphism
in the second Koszul localization. Its former perfect-cone hypothesis is
discharged on the same native cone by the verified Tate resolution. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
open CategoryTheory BoundedCoh SYStalk.StalkBounded BoundedQuotient
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def selectedKoszulPerfIso_actual31 (a : Affine F) (hF : F ≠ 0) :
    (qKoszulPerf31 s).obj ((KoszulBounded31.q31 F).obj (literalKoszulObj31 (selectedLiteralFold31 hb))) ≅
      (qKoszulPerf31 s).obj ((KoszulBounded31.q31 F).obj (nativeKoszulObj31 s (object (Coh.residue R)))) :=
  selectedKoszulPerfIso31 s h hb a (selectedNativeCone31_perfect_actual k s h hb hF)

theorem selectedKoszulPerfIso_hom_actual31 (a : Affine F) (hF : F ≠ 0) :
    (selectedKoszulPerfIso_actual31 s h hb a hF).hom =
      (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb)) :=
  selectedKoszulPerfIso_hom31 s h hb a (selectedNativeCone31_perfect_actual k s h hb hF)

theorem selectedKoszulPerfIso_inv_actual31 (a : Affine F) (hF : F ≠ 0) :
    (selectedKoszulPerfIso_actual31 s h hb a hF).inv =
      (nativeKoszulAfterPerf31 s).map
        (selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)).inv ≫
        (qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).hom :=
  selectedKoszulPerfIso_inv31 s h hb a (selectedNativeCone31_perfect_actual k s h hb hF)

theorem selectedKoszulEntryStrict_isIso_afterPerf_actual31 (a : Affine F) (hF : F ≠ 0) :
    IsIso ((qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb))) := by
  rw [← selectedKoszulPerfIso_hom_actual31 s h hb a hF]
  infer_instance

#print axioms selectedKoszulPerfIso_actual31
#print axioms selectedKoszulPerfIso_hom_actual31
#print axioms selectedKoszulPerfIso_inv_actual31
#print axioms selectedKoszulEntryStrict_isIso_afterPerf_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
