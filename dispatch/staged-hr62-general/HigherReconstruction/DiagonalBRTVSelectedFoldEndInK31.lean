import HigherReconstruction.DiagonalBRTVSelectedFoldEndLift31
import HigherReconstruction.DiagonalBRTVLiteralKoszulPerfNaturality31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! Natural transport of arbitrary original selected cokernel
endomorphisms to the same literal E_Q in the actual second K model.
There is no comparison with the separately chosen original S here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita DiagonalMixed
open CategoryTheory BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev selectedCohAfterPerf31 : OriginalCohCat31 R ⥤ nativeKoszulSecondDerived31 s :=
  OriginalCohCat31.stalkFunctor31 R ⋙ qAc R ⋙ qPerf31 R ⋙ nativeKoszulAfterPerf31 s

abbrev selectedFoldCokIsoInK31 (a : Affine F) :=
  (qKoszulPerf31 s).mapIso (selectedKoszulFoldQIso31 s hb a)

abbrev selectedCokerEndInK31
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M) :=
  (selectedCohAfterPerf31 s).map (show (⟨s.cokernel (point hb)⟩ : OriginalCohCat31 R) ⟶
    ⟨s.cokernel (point hb)⟩ from f)

abbrev selectedLiteralEndInK31
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (selectedLiteralFold31 hb) (selectedLiteralFold31 hb) 0) :=
  (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))

theorem selectedFoldEndInK_square31 (a : Affine F)
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M)
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (selectedLiteralFold31 hb) (selectedLiteralFold31 hb) 0)
    (hx : (s.onLiteralClosedCoker31 x).comp (s.isoCok (point hb)).toLinearMap =
      (s.isoCok (point hb)).toLinearMap.comp f) :
    selectedCokerEndInK31 s hb f ≫ (selectedFoldCokIsoInK31 s hb a).hom =
      (selectedFoldCokIsoInK31 s hb a).hom ≫ selectedLiteralEndInK31 s hb x := by
  let C : OriginalCohCat31 R := ⟨s.cokernel (point hb)⟩
  let E : OriginalCohCat31 R := ⟨s.entryCok (selectedLiteralFold31 hb).down⟩
  let L := selectedCohAfterPerf31 s
  let p : C ⟶ E := (s.isoCok (point hb)).toLinearMap
  let u : C ⟶ C := f
  let v : E ⟶ E := s.onLiteralClosedCoker31 x
  let J := literalKoszulPerfAugIso31 s (selectedLiteralFold31 hb) a
  let T := selectedFoldCokIsoInK31 s hb a
  let X := selectedLiteralEndInK31 s hb x
  have hp : u ≫ p = p ≫ v := hx.symm
  have hG : L.map u ≫ L.map p = L.map p ≫ L.map v := by
    rw [← L.map_comp,← L.map_comp,hp]
  have hX : X = J.hom ≫ L.map v ≫ J.inv :=
    literalKoszulPerfAug_conjugation31 s x a
  have hT : T.hom = L.map p ≫ J.inv := by
    let d := nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F
    let a' := literalKoszulQAugIso31 s (selectedLiteralFold31 hb) a
    change (qKoszulPerf31 s).map (d.map (SYStalk.FoldFirstTheta.foldArrow s hb) ≫ a'.inv) =
      L.map p ≫ (qKoszulPerf31 s).map a'.inv
    rw [Functor.map_comp]
    exact congrArg (fun z => z ≫ (qKoszulPerf31 s).map a'.inv)
      (nativeKoszulAfterPerf_map31 s (SYStalk.FoldFirstTheta.foldArrow s hb)).symm
  change L.map u ≫ T.hom = T.hom ≫ X
  rw [hT]
  calc
    _ = (L.map u ≫ L.map p) ≫ J.inv := (CategoryTheory.Category.assoc _ _ _).symm
    _ = (L.map p ≫ L.map v) ≫ J.inv := congrArg (fun q => q ≫ J.inv) hG
    _ = L.map p ≫ (L.map v ≫ J.inv) := CategoryTheory.Category.assoc _ _ _
    _ = (L.map p ≫ J.inv) ≫ X := by rw [hX,CategoryTheory.Category.assoc,Iso.inv_hom_id_assoc]

#print axioms selectedFoldEndInK_square31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
