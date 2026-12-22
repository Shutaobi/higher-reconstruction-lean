import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralArrows31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerFunctor31

/-! Termwise projective strict Koszul arrows act on the actual chosen
Raw singular model by the original ordinary cokernels of their Fold.
This is before either derived localization; no separately chosen
Orlov comparison is identified by this construction. -/

noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31 CategoryTheory
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet

universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
variable {Q T V : KoszulBounded31 A.normalized.potential}
set_option maxRecDepth 4800

def foldOriginalMark31 (Q : KoszulBounded31 A.normalized.potential)
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i)) :
    U.singular.model.Obj :=
  U.singular.coh.atModule ((Source.presentation A e).entryCok (foldLiteralLabel31 Q hQ).down)

def foldOriginalHZero31
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))
    (hT : ∀ i, Module.Projective (P k I) (T.base.cochain.X i))
    (f : Q ⟶ T) : U.singular.model.dg.Hom
      (foldOriginalMark31 U Q hQ) (foldOriginalMark31 U T hT) 0 :=
  literalCokerHZero31 U (Table.degreeZero (foldLiteralClosed31 hQ hT f))

include nz

theorem foldOriginalHZero_read31
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))
    (hT : ∀ i, Module.Projective (P k I) (T.base.cochain.X i))
    (f : Q ⟶ T) :
    foldOriginalHZero31 U hQ hT f =
      U.singular.coh.fromMap
        (M:=(Source.presentation A e).entryCok (foldLiteralLabel31 Q hQ).down)
        (N:=(Source.presentation A e).entryCok (foldLiteralLabel31 T hT).down)
        ((Source.presentation A e).onLiteralClosedCoker31 (foldLiteralClosed31 hQ hT f)) :=
  literalCokerHZero_cls31 U nz (foldLiteralClosed31 hQ hT f)

theorem foldOriginalHZero_one31
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i)) :
    foldOriginalHZero31 U hQ hQ (𝟙 Q) = U.singular.model.dg.ident (foldOriginalMark31 U Q hQ) := by
  have hh : foldLiteralClosed31 hQ hQ (𝟙 Q) =
      Z2.literalClosedOne31 (algebraMap k (P k I)) (foldLiteralLabel31 Q hQ) :=
    Subtype.ext (foldLiteralClosed_id31 hQ)
  unfold foldOriginalHZero31
  rw [hh]
  exact literalCokerHZero_one31 U nz (foldLiteralLabel31 Q hQ)

theorem foldOriginalHZero_comp31
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))
    (hT : ∀ i, Module.Projective (P k I) (T.base.cochain.X i))
    (hV : ∀ i, Module.Projective (P k I) (V.base.cochain.X i))
    (f : Q ⟶ T) (g : T ⟶ V) :
    foldOriginalHZero31 U hQ hV (f ≫ g) =
      U.singular.model.dg.comp (zero_add (0:ℤ))
        (foldOriginalHZero31 U hT hV g) (foldOriginalHZero31 U hQ hT f) := by
  let D := (ordinary A.normalized.potential).model.dg
  let a : D.ZMap (foldLiteralLabel31 Q hQ) (foldLiteralLabel31 T hT) 0 :=
    foldLiteralClosed31 hQ hT f
  let b : D.ZMap (foldLiteralLabel31 T hT) (foldLiteralLabel31 V hV) 0 :=
    foldLiteralClosed31 hT hV g
  have hh : foldLiteralClosed31 hQ hV (f ≫ g) = D.zcomp (zero_add (0:ℤ)) b a :=
    Subtype.ext (foldLiteralClosed_comp31 hQ hT hV f g)
  change literalCokerHZero31 U (Table.degreeZero (foldLiteralClosed31 hQ hV (f ≫ g))) =
    U.singular.model.dg.comp (zero_add (0:ℤ)) (literalCokerHZero31 U (Table.degreeZero b))
      (literalCokerHZero31 U (Table.degreeZero a))
  rw [hh]
  exact (congrArg (literalCokerHZero31 U)
    (D.comp_cls (zero_add (0:ℤ)) b a).symm).trans
      (literalCokerHZero_comp31 U nz (Table.degreeZero b) (Table.degreeZero a))

#print axioms foldOriginalMark31
#print axioms foldOriginalHZero_read31
#print axioms foldOriginalHZero_one31
#print axioms foldOriginalHZero_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
