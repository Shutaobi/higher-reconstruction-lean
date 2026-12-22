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

omit [Fintype I] in
private theorem nativeFoldDegreeZeroCongr31 {D : Table.{u,u,u+1} k (Z2.Label F)}
    {Q T : Z2.Label F} {x y : D.ZMap Q T 0} (h : x.val = y.val) :
    Table.degreeZero x = Table.degreeZero y :=
  congrArg (fun z : D.ZMap Q T 0 => Table.degreeZero z) (Subtype.ext h)

private theorem nativeFoldDegreeZeroOne31 {A : KoszulBounded31 F}
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    Table.degreeZero (foldLiteralClosed31 hA hA (𝟙 A)) =
      (nativeFoldLiteralTable31 F).ident (foldLiteralLabel31 A hA) := by
  let D := nativeFoldLiteralTable31 F
  let Q := foldLiteralLabel31 A hA
  let x : D.ZMap Q Q 0 := foldLiteralClosed31 hA hA (𝟙 A)
  let y : D.ZMap Q Q 0 := Z2.literalClosedOne31 (algebraMap k (P k I)) Q
  exact nativeFoldDegreeZeroCongr31 (F:=F) (D:=D) (x:=x) (y:=y)
    (foldLiteralClosed_id31 hA)

omit [Fintype I] in
private theorem nativeFoldDegreeZeroCompOfValues31
    {D : Table.{u,u,u+1} k (Z2.Label F)} {Q T V : Z2.Label F}
    (x : D.ZMap Q T 0) (y : D.ZMap T V 0) (z : D.ZMap Q V 0)
    (e : z.val = D.m (zero_add (0:ℤ)) y.val x.val) :
    Table.degreeZero z =
      D.comp (zero_add (0:ℤ)) (Table.degreeZero y) (Table.degreeZero x) := by
  have h : z = D.zcomp (zero_add (0:ℤ)) y x := Subtype.ext e
  exact (congrArg (fun a : D.ZMap Q V 0 => Table.degreeZero a) h).trans
    (D.comp_cls (zero_add (0:ℤ)) y x).symm

private theorem nativeFoldDegreeZeroComp31 {A B C : KoszulBounded31 F}
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
    (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))
    (f : A ⟶ B) (g : B ⟶ C) :
    Table.degreeZero (foldLiteralClosed31 hA hC (f ≫ g)) =
      (nativeFoldLiteralTable31 F).comp (zero_add (0:ℤ))
        (Table.degreeZero (foldLiteralClosed31 hB hC g)) (Table.degreeZero (foldLiteralClosed31 hA hB f)) :=
  nativeFoldDegreeZeroCompOfValues31 (F:=F) (D:=nativeFoldLiteralTable31 F)
    (Q:=foldLiteralLabel31 A hA) (T:=foldLiteralLabel31 B hB) (V:=foldLiteralLabel31 C hC)
    (foldLiteralClosed31 hA hB f) (foldLiteralClosed31 hB hC g)
    (foldLiteralClosed31 hA hC (f ≫ g)) (foldLiteralClosed_comp31 hA hB hC f g)

def nativeFoldLiteralHZeroFunctor31 :
    ProjectiveStage31 F ⥤ Table.OriginalHZeroObj31 (nativeFoldLiteralTable31 F) where
  obj X := ⟨nativeFoldHZeroLabel31 F X⟩
  map {X Y} f := nativeFoldHZeroClass31 F (X:=X) (Y:=Y) f
  map_id X := nativeFoldDegreeZeroOne31 F (A:=X.base) X.projective
  map_comp {X Y W} f g := nativeFoldDegreeZeroComp31 F
    X.projective Y.projective W.projective (show X.base ⟶ Y.base from f) (show Y.base ⟶ W.base from g)

theorem nativeFoldLiteralHZeroFunctor_read31 {X Y : ProjectiveStage31 F} (f : X ⟶ Y) :
    (nativeFoldLiteralHZeroFunctor31 F).map f =
      Table.degreeZero (foldLiteralClosed31 X.projective Y.projective
        (show X.base ⟶ Y.base from f)) := rfl

#print axioms nativeFoldLiteralHZeroFunctor31
#print axioms nativeFoldLiteralHZeroFunctor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
