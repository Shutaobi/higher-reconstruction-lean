import HigherReconstruction.DiagonalBRTVSelectedKoszulSecond31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31

/-! The same selected literal fold arrow is invertible in the actual
second Koszul model once the specific native R-cone is perfect. Its
inverse is transported from the preexisting genuine selected inverse. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open CategoryTheory BoundedCoh SYStalk.StalkBounded BoundedQuotient
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def selectedKoszulPerfIso31 (a : Affine F)
    (hc : nativePerfectK31 R (selectedNativeCone31 k s h hb)) :
    (qKoszulPerf31 s).obj ((KoszulBounded31.q31 F).obj (literalKoszulObj31 (selectedLiteralFold31 hb))) ≅
      (qKoszulPerf31 s).obj ((KoszulBounded31.q31 F).obj (nativeKoszulObj31 s (object (Coh.residue R)))) :=
  ((qKoszulPerf31 s).mapIso (selectedKoszulFoldQIso31 s hb a)).symm.trans
    ((nativeKoszulAfterPerf31 s).mapIso (selectedCommonPerfIso31 k s h hb hc))

theorem selectedKoszulPerfIso_hom31 (a : Affine F)
    (hc : nativePerfectK31 R (selectedNativeCone31 k s h hb)) :
    (selectedKoszulPerfIso31 s h hb a hc).hom =
      (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb)) := by
  change (qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).inv ≫
      (nativeKoszulAfterPerf31 s).map (selectedCommonPerfIso31 k s h hb hc).hom = _
  rw [selectedCommonPerfIso31_hom k s h hb hc,selectedKoszulAfterPerf31 s h hb a,← CategoryTheory.Category.assoc]
  have hi := ((qKoszulPerf31 s).mapIso (selectedKoszulFoldQIso31 s hb a)).inv_hom_id
  change (qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).inv ≫
    (qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).hom = 𝟙 _ at hi
  rw [hi,CategoryTheory.Category.id_comp]

theorem selectedKoszulPerfIso_inv31 (a : Affine F)
    (hc : nativePerfectK31 R (selectedNativeCone31 k s h hb)) :
    (selectedKoszulPerfIso31 s h hb a hc).inv =
      (nativeKoszulAfterPerf31 s).map (selectedCommonPerfIso31 k s h hb hc).inv ≫
        (qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).hom := rfl

#print axioms selectedKoszulPerfIso31
#print axioms selectedKoszulPerfIso_hom31
#print axioms selectedKoszulPerfIso_inv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
