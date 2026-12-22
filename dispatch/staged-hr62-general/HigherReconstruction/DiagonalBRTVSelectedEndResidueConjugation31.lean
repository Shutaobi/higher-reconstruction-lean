import HigherReconstruction.DiagonalBRTVSelectedFoldEndInK31
import HigherReconstruction.DiagonalBRTVSelectedKoszulPerfInverseActual31

/-! The selected true residue endomorphism is the same whether reached
from the original ordinary cokernel endomorphism or its literal closed
lift, using the actual selected alpha, its inverse and the same Fold. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita DiagonalMixed
open CategoryTheory BoundedCoh BoundedQuotient SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev selectedCokerResidueIsoInK31 (hF : F ≠ 0) :=
  (nativeKoszulAfterPerf31 s).mapIso
    (selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF))

theorem selectedEnd_residue_conj_afterPerf31 (a : Affine F) (hF : F ≠ 0)
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M)
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (selectedLiteralFold31 hb) (selectedLiteralFold31 hb) 0)
    (hx : (s.onLiteralClosedCoker31 x).comp (s.isoCok (point hb)).toLinearMap =
      (s.isoCok (point hb)).toLinearMap.comp f) :
    (selectedKoszulPerfIso_actual31 s h hb a hF).inv ≫ selectedLiteralEndInK31 s hb x ≫
      (selectedKoszulPerfIso_actual31 s h hb a hF).hom =
    (selectedCokerResidueIsoInK31 s h hb hF).inv ≫ selectedCokerEndInK31 s hb f ≫
      (selectedCokerResidueIsoInK31 s h hb hF).hom := by
  let T := selectedFoldCokIsoInK31 s hb a
  let J := selectedCokerResidueIsoInK31 s h hb hF
  let L := selectedCokerEndInK31 s hb f
  let X := selectedLiteralEndInK31 s hb x
  have hT : L ≫ T.hom = T.hom ≫ X := selectedFoldEndInK_square31 s hb a f x hx
  have hh : T.hom ≫ X ≫ T.inv = L := by
    rw [← CategoryTheory.Category.assoc,← hT,CategoryTheory.Category.assoc,T.hom_inv_id,
      CategoryTheory.Category.comp_id]
  change (J.inv ≫ T.hom) ≫ X ≫ (T.inv ≫ J.hom) = J.inv ≫ L ≫ J.hom
  calc
    _ = J.inv ≫ (T.hom ≫ X ≫ T.inv) ≫ J.hom := by simp only [CategoryTheory.Category.assoc]
    _ = _ := by rw [hh]

theorem selectedEnd_residue_conj_has_literal31 (a : Affine F) (hF : F ≠ 0)
    (hnz : Function.Injective (fun p : P k I => F*p))
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M) :
    ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap
        (selectedLiteralFold31 hb) (selectedLiteralFold31 hb) 0,
      s.onLiteralClosedCoker31 x = selectedFoldEndOnEntry31 s hb f ∧
      (selectedKoszulPerfIso_actual31 s h hb a hF).inv ≫ selectedLiteralEndInK31 s hb x ≫
        (selectedKoszulPerfIso_actual31 s h hb a hF).hom =
      (selectedCokerResidueIsoInK31 s h hb hF).inv ≫ selectedCokerEndInK31 s hb f ≫
        (selectedCokerResidueIsoInK31 s h hb hF).hom := by
  obtain ⟨x,hx,hSq⟩ := selectedFoldEnd_closed_lift31 s hb hnz f
  exact ⟨x,hx,selectedEnd_residue_conj_afterPerf31 s h hb a hF f x hSq⟩

#print axioms selectedEnd_residue_conj_afterPerf31
#print axioms selectedEnd_residue_conj_has_literal31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
