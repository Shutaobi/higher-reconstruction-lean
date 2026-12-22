import HigherReconstruction.DiagonalBRTVOriginalOrlovLiteralNormalizationCore31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawCokerNaturality31

/-! The unrestricted *ordinary strict arrow* test of the chosen old
Orlov inverse on a genuine projective Fold arrow.  The composite uses
the supplied same-route eta and the exact existing frame coordinate.
It does not depend on a categorical wrapper around the literal Fold
class composition, or construct the same-route normalization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
variable {Q T : KoszulBounded31 A.normalized.potential}
variable (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))
variable (hT : ∀ i, Module.Projective (P k I) (T.base.cochain.X i))
set_option maxRecDepth 4700

private abbrev litObj31 (X : KoszulBounded31 A.normalized.potential)
    (hX : ∀ i, Module.Projective (P k I) (X.base.cochain.X i)) :
    Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential) :=
  ⟨foldLiteralLabel31 X hX⟩

private abbrev oldObj31 (X : KoszulBounded31 A.normalized.potential)
    (hX : ∀ i, Module.Projective (P k I) (X.base.cochain.X i)) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  (originalOrlovLiteralInverseH031 U nz).obj (litObj31 X hX)

private abbrev frameObj31 (X : KoszulBounded31 A.normalized.potential)
    (hX : ∀ i, Module.Projective (P k I) (X.base.cochain.X i)) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨foldOriginalMark31 U X hX⟩

private abbrev directObj31 (X : KoszulBounded31 A.normalized.potential)
    (hX : ∀ i, Module.Projective (P k I) (X.base.cochain.X i)) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨foldOriginalDirectCokMark31 U X hX⟩

private def litArrow31 (f : Q ⟶ T) : litObj31 Q hQ ⟶ litObj31 T hT :=
  Table.degreeZero (foldLiteralClosed31 hQ hT f)

def nativeFoldSameOrlovArrow31 (f : Q ⟶ T) :
    oldObj31 U nz Q hQ ⟶ oldObj31 U nz T hT :=
  (originalOrlovLiteralInverseH031 U nz).map (litArrow31 hQ hT f)

def nativeFoldSameOrlovFrameIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    oldObj31 U nz Q hQ ≅ frameObj31 U Q hQ :=
  N.η (foldLiteralLabel31 Q hQ)

private def frameArrow31 (f : Q ⟶ T) : frameObj31 U Q hQ ⟶ frameObj31 U T hT :=
  foldOriginalHZero31 U hQ hT f

private def directArrow31 (f : Q ⟶ T) : directObj31 U Q hQ ⟶ directObj31 U T hT :=
  foldOriginalDirectCokArrow31 U hQ hT f

private def coordArrow31 : frameObj31 U Q hQ ⟶ directObj31 U Q hQ :=
  foldOriginalCokCoordArrow31 U hQ

def nativeFoldSameOrlovDirectOnArrowIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    oldObj31 U nz Q hQ ≅ directObj31 U Q hQ :=
  let c := coordArrow31 U hQ
  letI : IsIso c :=
    (Table.originalHZero_isIso_iff31 U.singular.model.dg
      (foldOriginalCokCoordArrow31 U (Q:=Q) hQ)).mpr (foldOriginalCokCoordArrow_invertible31 U hQ)
  (nativeFoldSameOrlovFrameIso31 U nz hQ N).trans (asIso c)

theorem nativeFoldSameOrlovArrow_frame31 (N : OriginalOrlovEntryNormalization31 U nz) (f : Q ⟶ T) :
    nativeFoldSameOrlovArrow31 U nz hQ hT f ≫ (nativeFoldSameOrlovFrameIso31 U nz hT N).hom =
      (nativeFoldSameOrlovFrameIso31 U nz hQ N).hom ≫ frameArrow31 U hQ hT f := by
  let u : oldObj31 U nz Q hQ ⟶ frameObj31 U Q hQ := (nativeFoldSameOrlovFrameIso31 U nz hQ N).hom
  let v : oldObj31 U nz T hT ⟶ frameObj31 U T hT := (nativeFoldSameOrlovFrameIso31 U nz hT N).hom
  let x : (originalOrlovLiteralTable31 A.normalized.potential).ZMap
      (foldLiteralLabel31 Q hQ) (foldLiteralLabel31 T hT) 0 := foldLiteralClosed31 hQ hT f
  let cx : frameObj31 U Q hQ ⟶ frameObj31 U T hT :=
    U.singular.coh.fromMap
      (M:=(Source.presentation A e).entryCok (foldLiteralLabel31 Q hQ).down)
      (N:=(Source.presentation A e).entryCok (foldLiteralLabel31 T hT).down)
      ((Source.presentation A e).onLiteralClosedCoker31 x)
  have hleft : nativeFoldSameOrlovArrow31 U nz hQ hT f ≫ v = u ≫ cx := N.on_cycle x
  have hright : frameArrow31 U hQ hT f = cx := foldOriginalHZero_read31 U nz hQ hT f
  exact hleft.trans (congrArg (fun a : frameObj31 U Q hQ ⟶ frameObj31 U T hT => u ≫ a) hright.symm)

private theorem horizontalSquares31
    {D : Type*} [Category D] {A B X Y P R : D}
    (f : A ⟶ B) (g : X ⟶ Y) (h : P ⟶ R)
    (i : A ⟶ X) (j : B ⟶ Y) (a : X ⟶ P) (b : Y ⟶ R)
    (p : f ≫ j = i ≫ g) (q : g ≫ b = a ≫ h) :
    f ≫ (j ≫ b) = (i ≫ a) ≫ h := by
  calc
    _ = (f ≫ j) ≫ b := (CategoryTheory.Category.assoc _ _ _).symm
    _ = (i ≫ g) ≫ b := congrArg (fun z => z ≫ b) p
    _ = i ≫ (g ≫ b) := CategoryTheory.Category.assoc _ _ _
    _ = i ≫ (a ≫ h) := congrArg (fun z => i ≫ z) q
    _ = _ := (CategoryTheory.Category.assoc _ _ _).symm

theorem nativeFoldSameOrlovArrow_direct31 (N : OriginalOrlovEntryNormalization31 U nz) (f : Q ⟶ T) :
    nativeFoldSameOrlovArrow31 U nz hQ hT f ≫ (nativeFoldSameOrlovDirectOnArrowIso31 U nz hT N).hom =
      (nativeFoldSameOrlovDirectOnArrowIso31 U nz hQ N).hom ≫ directArrow31 U hQ hT f := by
  let i := (nativeFoldSameOrlovFrameIso31 U nz hQ N).hom
  let j := (nativeFoldSameOrlovFrameIso31 U nz hT N).hom
  have hcoord : frameArrow31 U hQ hT f ≫ coordArrow31 U hT =
      coordArrow31 U hQ ≫ directArrow31 U hQ hT f :=
    foldOriginalDirectCok_natural31 U nz hQ hT f
  exact horizontalSquares31
    (nativeFoldSameOrlovArrow31 U nz hQ hT f) (frameArrow31 U hQ hT f)
    (directArrow31 U hQ hT f) i j (coordArrow31 U hQ) (coordArrow31 U hT)
    (nativeFoldSameOrlovArrow_frame31 U nz hQ hT N f) hcoord

#print axioms nativeFoldSameOrlovArrow31
#print axioms nativeFoldSameOrlovDirectOnArrowIso31
#print axioms nativeFoldSameOrlovArrow_frame31
#print axioms nativeFoldSameOrlovArrow_direct31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
