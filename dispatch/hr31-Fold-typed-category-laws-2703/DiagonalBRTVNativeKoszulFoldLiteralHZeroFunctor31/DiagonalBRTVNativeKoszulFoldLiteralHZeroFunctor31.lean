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

private abbrev nativeFoldHZeroLabel31 (X : ProjectiveStage31 F) : Z2.Label F :=
  foldLiteralLabel31 X.base X.projective

private def nativeFoldHZeroClass31 {X Y : ProjectiveStage31 F} (f : X ⟶ Y) :
    (nativeFoldLiteralTable31 F).Hom (nativeFoldHZeroLabel31 F X) (nativeFoldHZeroLabel31 F Y) 0 :=
  Table.degreeZero (foldLiteralClosed31 X.projective Y.projective (show X.base ⟶ Y.base from f))

private theorem nativeFoldHZeroClass_one31 (X : ProjectiveStage31 F) :
    nativeFoldHZeroClass31 F (𝟙 X) =
      (nativeFoldLiteralTable31 F).ident (nativeFoldHZeroLabel31 F X) := by
  let Q := nativeFoldHZeroLabel31 F X
  let z : (nativeFoldLiteralTable31 F).ZMap Q Q 0 :=
    foldLiteralClosed31 X.projective X.projective (𝟙 X.base)
  let w : (nativeFoldLiteralTable31 F).ZMap Q Q 0 :=
    Z2.literalClosedOne31 (algebraMap k (P k I)) Q
  have e : z = w := Subtype.ext (foldLiteralClosed_id31 X.projective)
  exact congrArg (fun a : (nativeFoldLiteralTable31 F).ZMap Q Q 0 => Table.degreeZero a) e

private theorem nativeFoldHZeroClass_comp31 {X Y W : ProjectiveStage31 F} (f : X ⟶ Y) (g : Y ⟶ W) :
    nativeFoldHZeroClass31 F (f ≫ g) = (nativeFoldLiteralTable31 F).comp (zero_add (0:ℤ))
      (nativeFoldHZeroClass31 F g) (nativeFoldHZeroClass31 F f) := by
  let Q := nativeFoldHZeroLabel31 F X
  let T := nativeFoldHZeroLabel31 F Y
  let V := nativeFoldHZeroLabel31 F W
  let f' : X.base ⟶ Y.base := f
  let g' : Y.base ⟶ W.base := g
  let x : (nativeFoldLiteralTable31 F).ZMap Q T 0 := foldLiteralClosed31 X.projective Y.projective f'
  let y : (nativeFoldLiteralTable31 F).ZMap T V 0 := foldLiteralClosed31 Y.projective W.projective g'
  let z : (nativeFoldLiteralTable31 F).ZMap Q V 0 :=
    (nativeFoldLiteralTable31 F).zcomp (zero_add (0:ℤ)) y x
  have e : foldLiteralClosed31 X.projective W.projective (f' ≫ g') = z :=
    Subtype.ext (foldLiteralClosed_comp31 X.projective Y.projective W.projective f' g')
  exact (congrArg (fun a : (nativeFoldLiteralTable31 F).ZMap Q V 0 => Table.degreeZero a) e).trans
    ((nativeFoldLiteralTable31 F).comp_cls (zero_add (0:ℤ)) y x).symm

def nativeFoldLiteralHZeroFunctor31 :
    ProjectiveStage31 F ⥤ Table.OriginalHZeroObj31 (nativeFoldLiteralTable31 F) where
  obj X := ⟨nativeFoldHZeroLabel31 F X⟩
  map {X Y} f := nativeFoldHZeroClass31 F (X:=X) (Y:=Y) f
  map_id X := nativeFoldHZeroClass_one31 F X
  map_comp {X Y W} f g := nativeFoldHZeroClass_comp31 F (X:=X) (Y:=Y) (W:=W) f g

theorem nativeFoldLiteralHZeroFunctor_read31 {X Y : ProjectiveStage31 F} (f : X ⟶ Y) :
    (nativeFoldLiteralHZeroFunctor31 F).map f =
      Table.degreeZero (foldLiteralClosed31 X.projective Y.projective
        (show X.base ⟶ Y.base from f)) := rfl

#print axioms nativeFoldLiteralHZeroFunctor31
#print axioms nativeFoldLiteralHZeroFunctor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
