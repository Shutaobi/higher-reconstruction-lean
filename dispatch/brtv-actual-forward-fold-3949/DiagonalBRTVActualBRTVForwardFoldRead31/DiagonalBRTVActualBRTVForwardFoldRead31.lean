import HigherReconstruction.DiagonalBRTVLiteralKoszulSecondAugment31
import HigherReconstruction.DiagonalBRTVActualArrowSquareMate31

/-! The actual BRTV forward fold on the native K second localization
can be read back on the *same* literal coherent cokernel by the
verified forward augmentation alone. No global inverse for derived
restriction and no identification of H0 enhanced models is used.
The fold functor and its literal d+h readback are explicit inputs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

abbrev actualBRTVForwardLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => actualBRTVForwardLiteralTable31 k F

abbrev ActualBRTVForwardFoldFunctor31 :=
  s.nativeKoszulSecondDerived31 ⥤ Table.OriginalHZeroObj31 (ℒ)

abbrev actualBRTVForwardLiteralArrow31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    s.literalSecondK31 Q ⟶ s.literalSecondK31 T :=
  (s.qKoszulPerf31).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))

abbrev actualBRTVForwardNativeCokerArrow31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    s.literalCokerSecondR31 Q ⟶ s.literalCokerSecondR31 T :=
  (qPerf31 R).map ((qAc R).map (s.literalKoszulCokChainR31 x))

structure ActualBRTVForwardFoldRead31 (H : ActualBRTVForwardFoldFunctor31 k s) where
  iso (Q : Z2.Label F) :
    H.obj (s.literalSecondK31 Q) ≅ (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ))
  read {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (H.map (actualBRTVForwardLiteralArrow31 k s x))
      (iso Q).hom (iso T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

variable {H : ActualBRTVForwardFoldFunctor31 k s}
variable (w : ActualBRTVForwardFoldRead31 k s H) (a : Affine F)

def actualBRTVForwardFoldAtCoker31 (Q : Z2.Label F) :
    (s.nativeKoszulAfterPerf31 ⋙ H).obj (s.literalCokerSecondR31 Q) ≅
      (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) :=
  H.mapIso ((s.literalKSecondAugIso31 Q a).symm) ≪≫ w.iso Q

theorem actualBRTVForwardFoldAtCoker_read31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31
      ((s.nativeKoszulAfterPerf31 ⋙ H).map (actualBRTVForwardNativeCokerArrow31 k s x))
      (actualBRTVForwardFoldAtCoker31 k s w a Q).hom
      (actualBRTVForwardFoldAtCoker31 k s w a T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) := by
  let i := s.literalKSecondAugIso31 Q a
  let j := s.literalKSecondAugIso31 T a
  let f := actualBRTVForwardLiteralArrow31 k s x
  let g := actualBRTVForwardNativeCokerArrow31 k s x
  have h₀ : actualArrowSquare31 f i.hom j.hom ((s.nativeKoszulAfterPerf31).map g) :=
    s.literalKSecondAug_naturality31 a x
  have h₁ := actualArrowSquare_reverseIsos31 i j h₀
  have h₂ := actualArrowSquare_mapFunctor31 H h₁
  exact actualArrowSquare_join31 h₂ (w.read x)

#print axioms ActualBRTVForwardFoldRead31
#print axioms actualBRTVForwardFoldAtCoker31
#print axioms actualBRTVForwardFoldAtCoker_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
