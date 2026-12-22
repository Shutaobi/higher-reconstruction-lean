import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralArrows31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveStage31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31

/-! Fold on genuine strict bounded termwise-projective K-modules,
valued in the actual literal matrix-factorization H⁰ category. This
packages already specified carrier maps; no localization is used. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] (F : P k I)
set_option maxRecDepth 4700

abbrev nativeFoldLiteralTable31 : Table k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

local notation "ℒ" => nativeFoldLiteralTable31 F

def nativeFoldLiteralHZeroFunctor31 :
    ProjectiveStage31 F ⥤ Table.OriginalHZeroObj31 (ℒ) where
  obj X := ⟨foldLiteralLabel31 X.base X.projective⟩
  map {X Y} f := Table.degreeZero (foldLiteralClosed31 X.projective Y.projective
    (show X.base ⟶ Y.base from f))
  map_id X := by
    let Q := foldLiteralLabel31 X.base X.projective
    let z := foldLiteralClosed31 X.projective X.projective (𝟙 X.base)
    have e : z = Z2.literalClosedOne31 (algebraMap k (P k I)) Q :=
      Subtype.ext (foldLiteralClosed_id31 X.projective)
    exact congrArg (fun a : (ℒ).ZMap Q Q 0 => Table.degreeZero a) e
  map_comp {X Y W} f g := by
    let Q := foldLiteralLabel31 X.base X.projective
    let T := foldLiteralLabel31 Y.base Y.projective
    let V := foldLiteralLabel31 W.base W.projective
    let f' : X.base ⟶ Y.base := f
    let g' : Y.base ⟶ W.base := g
    let x : (ℒ).ZMap Q T 0 := foldLiteralClosed31 X.projective Y.projective f'
    let y : (ℒ).ZMap T V 0 := foldLiteralClosed31 Y.projective W.projective g'
    let z : (ℒ).ZMap Q V 0 := (ℒ).zcomp (zero_add (0:ℤ)) y x
    have e : foldLiteralClosed31 X.projective W.projective (f' ≫ g') = z :=
      Subtype.ext (foldLiteralClosed_comp31 X.projective Y.projective W.projective f' g')
    exact (congrArg (fun a : (ℒ).ZMap Q V 0 => Table.degreeZero a) e).trans
      ((ℒ).comp_cls (zero_add (0:ℤ)) y x).symm

theorem nativeFoldLiteralHZeroFunctor_read31 {X Y : ProjectiveStage31 F} (f : X ⟶ Y) :
    (nativeFoldLiteralHZeroFunctor31 F).map f =
      Table.degreeZero (foldLiteralClosed31 X.projective Y.projective
        (show X.base ⟶ Y.base from f)) := rfl

#print axioms nativeFoldLiteralHZeroFunctor31
#print axioms nativeFoldLiteralHZeroFunctor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
