import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The canonical ordinary cokernel functor of actual literal
factorizations into the actual bounded/perfect quotient model. Its
well-definedness uses the native perfect contraction, not any old Raw
fixture or assumed Orlov/Projection arrow compatibility. This is the
literal H⁰ candidate for the coker side of the named BRTV comparison;
a dg comparison is not inferred from this ordinary functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (exacts cls_pick)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T W : Z2.Label F}
set_option maxRecDepth 4300

private abbrev canonicalLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => canonicalLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)

theorem actualSYReference_literalCoker_class_congr31 (a : Affine F)
    (x y : (ℒ).ZMap Q T 0) (h : Table.degreeZero x = Table.degreeZero y) :
    (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 x) =
    (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 y) := by
  obtain ⟨P,hP,f,g,hfg⟩ :=
    (s.originalLiteralStableCoker_class_iff31 x y a.nonzerodivisor).mp h
  letI : Module.Projective R P.M := hP
  apply sub_eq_zero.mp
  rw [← map_sub, hfg]
  exact actualSYReference_factorProjective_zero31 k f g

def actualSYReferenceLiteralCokerHom31 (x : (ℒ).Hom Q T 0) :
    (S).model.dg.Hom ((S).coh.atModule (s.entryCok Q.down))
      ((S).coh.atModule (s.entryCok T.down)) 0 :=
  (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
    (s.onLiteralClosedCoker31 (DiagonalClasses.pick ((ℒ).hom Q T) 0 x))

theorem actualSYReferenceLiteralCokerHom_cls31 (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    actualSYReferenceLiteralCokerHom31 k s (Table.degreeZero x) =
      (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 x) :=
  actualSYReference_literalCoker_class_congr31 k s a _ _ (cls_pick _)

theorem actualSYReferenceLiteralCokerHom_ident31 (a : Affine F) (Q : Z2.Label F) :
    actualSYReferenceLiteralCokerHom31 k s ((ℒ).ident Q) =
      (S).model.dg.ident ((S).coh.atModule (s.entryCok Q.down)) := by
  change actualSYReferenceLiteralCokerHom31 k s
    (Table.degreeZero (Z2.literalClosedOne31 (algebraMap k (P k I)) Q)) = _
  rw [actualSYReferenceLiteralCokerHom_cls31 k s a, s.onLiteralClosedCoker_one31, (S).coh.one]

theorem actualSYReferenceLiteralCokerHom_comp31 (a : Affine F)
    (y : (ℒ).Hom T W 0) (x : (ℒ).Hom Q T 0) :
    actualSYReferenceLiteralCokerHom31 k s ((ℒ).comp (zero_add (0:ℤ)) y x) =
      (S).model.dg.comp (zero_add (0:ℤ))
        (actualSYReferenceLiteralCokerHom31 k s y) (actualSYReferenceLiteralCokerHom31 k s x) := by
  obtain ⟨f,rfl⟩ := (exacts ((ℒ).hom T W) 0).mkQ_surjective y
  obtain ⟨g,rfl⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective x
  rw [(ℒ).comp_cls (zero_add (0:ℤ)) f g]
  rw [actualSYReferenceLiteralCokerHom_cls31 k s a, actualSYReferenceLiteralCokerHom_cls31 k s a,
    actualSYReferenceLiteralCokerHom_cls31 k s a]
  exact (congrArg ((S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok W.down))
    (s.onLiteralClosedCoker_comp31 f g)).trans
    ((S).coh.mul (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (T:=s.entryCok W.down)
      (s.onLiteralClosedCoker31 g) (s.onLiteralClosedCoker31 f))

def actualSYReferenceLiteralCokerFunctor31 (a : Affine F) :
    Table.OriginalHZeroObj31 (ℒ) ⥤ Table.OriginalHZeroObj31 (S).model.dg where
  obj Q := ⟨(S).coh.atModule (s.entryCok Q.val.down)⟩
  map {Q T} x := actualSYReferenceLiteralCokerHom31 k s (Q:=Q.val) (T:=T.val) x
  map_id Q := actualSYReferenceLiteralCokerHom_ident31 k s a Q.val
  map_comp {Q T W} x y := actualSYReferenceLiteralCokerHom_comp31 k s a
    (Q:=Q.val) (T:=T.val) (W:=W.val) y x

theorem actualSYReferenceLiteralCokerFunctor_read31 (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).map
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) =
    (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 x) :=
  actualSYReferenceLiteralCokerHom_cls31 k s a x

#print axioms actualSYReference_literalCoker_class_congr31
#print axioms actualSYReferenceLiteralCokerHom_cls31
#print axioms actualSYReferenceLiteralCokerHom_ident31
#print axioms actualSYReferenceLiteralCokerHom_comp31
#print axioms actualSYReferenceLiteralCokerFunctor31
#print axioms actualSYReferenceLiteralCokerFunctor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
