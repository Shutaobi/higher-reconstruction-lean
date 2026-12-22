import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31
import HigherReconstruction.DiagonalBRTVSYStalkFoldFirstTheta

/-! The actual selected PV map repeats on the literal folded two-term
strict K-module. The source comparison is built from its true cokernel
augmentation and the original Fold isomorphism. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open CategoryTheory BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev selectedLiteralFold31 : Z2.Label F := ⟨Z2.fold (point hb)⟩

def selectedKoszulEntryStrict31 :
    literalKoszulObj31 (selectedLiteralFold31 hb) ⟶ nativeKoszulObj31 s (object (Coh.residue R)) :=
  literalKoszulStrictAug31 s (selectedLiteralFold31 hb) ≫
    nativeKoszulHom31 s (SYStalk.FoldFirstTheta.entryArrow s h hb)

theorem selectedKoszulEntry_read31
    (z : (literalKoszulComplex31 (selectedLiteralFold31 hb)).cochain.X 0) :
    (selectedKoszulEntryStrict31 s h hb).val.app 0 z =
      SYStalk.FoldPV.entryAug s h hb ((LinearMap.range (selectedLiteralFold31 hb).down.d₁).mkQ
        (literalKoszulZero31 (selectedLiteralFold31 hb) z)) :=
  congrArg (SYStalk.FoldPV.entryAug s h hb)
    (literalKoszulAugChain_zero31 s (selectedLiteralFold31 hb) z)

def selectedKoszulFoldQIso31 (a : Affine F) :
    (KoszulBounded31.q31 F).obj (nativeKoszulObj31 s (object (s.cokernel (point hb)))) ≅
      (KoszulBounded31.q31 F).obj (literalKoszulObj31 (selectedLiteralFold31 hb)) :=
  ((nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F).mapIso (SYStalk.FoldFirstTheta.foldChainIso s hb)).trans
    (literalKoszulQAugIso31 s (selectedLiteralFold31 hb) a).symm

theorem selectedKoszulProjection31 (a : Affine F) :
    (nativeKoszulDerived31 s).map (SYStalk.SelectedFirstLocalization.selectedAc s h hb) =
      (selectedKoszulFoldQIso31 s hb a).hom ≫ (KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb) := by
  let d := nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F
  let a' := literalKoszulQAugIso31 s (selectedLiteralFold31 hb) a
  calc
    _ = d.map (SYStalk.SelectedFirstLocalization.selectedArrow s h hb) :=
      nativeKoszulDerived_map31 s (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)
    _ = d.map (SYStalk.FoldFirstTheta.foldArrow s hb) ≫ d.map (SYStalk.FoldFirstTheta.entryArrow s h hb) :=
      (congrArg d.map (SYStalk.FoldFirstTheta.selected_chain_through_fold s h hb)).trans
        (d.map_comp (SYStalk.FoldFirstTheta.foldArrow s hb) (SYStalk.FoldFirstTheta.entryArrow s h hb))
    _ = (d.map (SYStalk.FoldFirstTheta.foldArrow s hb) ≫ a'.inv) ≫
        (a'.hom ≫ d.map (SYStalk.FoldFirstTheta.entryArrow s h hb)) := by
      rw [Category.assoc,Iso.inv_hom_id_assoc]
    _ = _ := by
      change (d.map (SYStalk.FoldFirstTheta.foldArrow s hb) ≫ a'.inv) ≫
          (a'.hom ≫ d.map (SYStalk.FoldFirstTheta.entryArrow s h hb)) =
        (d.map (SYStalk.FoldFirstTheta.foldArrow s hb) ≫ a'.inv) ≫
          (KoszulBounded31.q31 F).map (literalKoszulStrictAug31 s (selectedLiteralFold31 hb) ≫
            nativeKoszulHom31 s (SYStalk.FoldFirstTheta.entryArrow s h hb))
      rw [Functor.map_comp]
      exact congrArg (fun t => (d.map (SYStalk.FoldFirstTheta.foldArrow s hb) ≫ a'.inv) ≫
        (t ≫ d.map (SYStalk.FoldFirstTheta.entryArrow s h hb)))
        (literalKoszulQAug_hom31 s (selectedLiteralFold31 hb) a)

#print axioms selectedKoszulEntryStrict31
#print axioms selectedKoszulEntry_read31
#print axioms selectedKoszulFoldQIso31
#print axioms selectedKoszulProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
