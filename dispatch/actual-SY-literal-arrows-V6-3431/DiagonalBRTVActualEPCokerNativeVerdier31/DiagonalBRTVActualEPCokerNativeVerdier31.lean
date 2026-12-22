import HigherReconstruction.DiagonalBRTVActualEPCokerCoherentArrowTypes31

/-! The two same-arrow readbacks are definitional, separately from
naturality. Thus neither an isomorphism of abstract object labels nor
a differently chosen derived projection is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u v w z
private theorem epFunctorMap_has_same_typed_arrow31 {C : Type u} {D : Type v}
    [Category.{w} C] [Category.{z} D] (G : C ⥤ D)
    {A B A' B' : C} (eA : A = A') (eB : B = B')
    (f : A ⟶ B) (g : A' ⟶ B') (h : HEq f g) : HEq (G.map f) (G.map g) := by
  subst A'
  subst B'
  have e : f = g := eq_of_heq h
  subst g
  exact HEq.rfl

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epLiteralNativeReadTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epLiteralNativeReadTable31 k F

def EPActualCokerNativeSecond_closedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ⟶
      (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨T⟩ :=
  (EPActualCokerIntoNativeSecond31 k s a hCW).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem EPActualCokerNativeSecond_literalMap_same31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    HEq (EPActualCokerNativeSecond_closedMap31 k s a hCW x)
      (EPActualCokerNativeSecond_typedMap31 k s hCW x) := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let Coker := actualSYReferenceLiteralCokerFunctor31 k s a
  let G := actualSYCoherentProjectionFunctor31 k (R:=R)
  let A := typedLiteralCokerCoherent31 k s Q
  let B := typedLiteralCokerCoherent31 k s T
  let f : (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ := Table.degreeZero x
  let g := typedLiteralSYCokerMap31 k s x
  have eA : Coker.obj ⟨Q⟩ = G.obj A := rfl
  have eB : Coker.obj ⟨T⟩ = G.obj B := rfl
  have hF := actualSYReferenceLiteralCokerFunctor_read31 k s a x
  have hG := typedLiteralSYCokerMap_read31 k s a x
  have hFG : HEq (Coker.map f) g :=
    (heq_of_eq hF).trans (heq_of_eq hG).symm
  change HEq (E.inverse.map (Coker.map f)) (E.inverse.map g)
  exact epFunctorMap_has_same_typed_arrow31 E.inverse eA eB (Coker.map f) g hFG

theorem EPActualCokerNativeSecond_objIso_homRead31 (Q : Z2.Label F) :
    HEq ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))
      (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom :=
  @HEq.rfl _ ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))

#print axioms EPActualCokerNativeSecond_literalMap_same31
#print axioms EPActualCokerNativeSecond_objIso_homRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
