import HigherReconstruction.DiagonalBRTVLiteralKoszulSecondBack31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! The actual two-term inverse to folding reads precisely as the
canonical coherent cokernel projection in the native SY model. This
is an ordinary readback on the *same* δ₁ and all literal closed arrows,
not a claimed dg Orlov construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
set_option maxRecDepth 4300

def nativeKSecondToActualSY31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence) :
    s.nativeKoszulSecondDerived31 ⥤ Table.OriginalHZeroObj31 (S).model.dg :=
  (s.nativeKoszulAfterPerf_equiv_of_first31 hFirst).inverse ⋙ actualSYReferenceSecondFunctor31 k

variable [Fintype I] {Q T : Z2.Label F}
private abbrev canonicalLiteralKTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => canonicalLiteralKTable31 k F

private abbrev literalKSecondArrow31 (x : (ℒ).ZMap Q T 0) :
    s.literalSecondK31 Q ⟶ s.literalSecondK31 T :=
  s.qKoszulPerf31.map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))

private abbrev literalOrdinarySecondArrow31 (x : (ℒ).ZMap Q T 0) :
    s.literalCokerSecondR31 Q ⟶ s.literalCokerSecondR31 T :=
  (qPerf31 R).map ((qAc R).map (s.literalKoszulCokChainR31 x))

private abbrev actualSYLiteralCoherentIso31 (Q : Z2.Label F) (a : Affine F) :
    (actualSYReferenceSecondFunctor31 k).obj (s.literalCokerSecondR31 Q) ≅
      (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ :=
  (actualSYReferenceSecondFunctor_coherentIso31 k).app ⟨s.entryCok Q.down⟩

private def literalKSecondBackInSYIso31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
    (Q : Z2.Label F) (a : Affine F) :
    (nativeKSecondToActualSY31 k s hFirst).obj (s.literalSecondK31 Q) ≅
      (actualSYReferenceSecondFunctor31 k).obj (s.literalCokerSecondR31 Q) :=
  (actualSYReferenceSecondFunctor31 k).mapIso (s.literalKoszulSecondBackAugIso31 hFirst Q a)

private theorem literalKSecondBackInSY_naturality31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
    (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    (nativeKSecondToActualSY31 k s hFirst).map (literalKSecondArrow31 k s x) ≫
      (literalKSecondBackInSYIso31 k s hFirst T a).hom =
    (literalKSecondBackInSYIso31 k s hFirst Q a).hom ≫
      (actualSYReferenceSecondFunctor31 k).map (literalOrdinarySecondArrow31 k s x) := by
  let E := s.nativeKoszulAfterPerf_equiv_of_first31 hFirst
  let Θ := actualSYReferenceSecondFunctor31 k (R:=R)
  let g := literalKSecondArrow31 k s x
  let ff := literalOrdinarySecondArrow31 k s x
  let dQ := (s.literalKoszulSecondBackAugIso31 hFirst Q a).hom
  let dT := (s.literalKoszulSecondBackAugIso31 hFirst T a).hom
  have h : E.inverse.map g ≫ dT = dQ ≫ ff :=
    s.literalKoszulSecondBackAug_naturality31 hFirst a x
  change Θ.map (E.inverse.map g) ≫ Θ.map dT = Θ.map dQ ≫ Θ.map ff
  rw [← Θ.map_comp, ← Θ.map_comp, h]

set_option maxHeartbeats 520000 in
private theorem actualSYLiteralCoherent_naturality31 (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    (actualSYReferenceSecondFunctor31 k).map (literalOrdinarySecondArrow31 k s x) ≫
      (actualSYLiteralCoherentIso31 k s T a).hom =
    (actualSYLiteralCoherentIso31 k s Q a).hom ≫
      (actualSYReferenceLiteralCokerFunctor31 k s a).map
        (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) := by
  let f₀ : (⟨s.entryCok Q.down⟩ : OriginalCohCat31 R) ⟶ ⟨s.entryCok T.down⟩ :=
    s.onLiteralClosedCoker31 x
  exact ((actualSYReferenceSecondFunctor_coherentIso31 k).hom.naturality f₀).trans
    (congrArg
      (fun v : (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ ⟶
          (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨T⟩ =>
        (actualSYLiteralCoherentIso31 k s Q a).hom ≫ v)
      (actualSYReferenceLiteralCokerFunctor_read31 k s a x).symm)

private theorem joinLiteralAugSquares31 {D : Type (u+1)} [Category.{u} D]
    {X X' Y Y' Z Z' : D} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {uX : X ⟶ Y} {uX' : X' ⟶ Y'} {vY : Y ⟶ Z} {vY' : Y' ⟶ Z'}
    (h₀ : f ≫ uX' = uX ≫ g) (h₁ : g ≫ vY' = vY ≫ h) :
    f ≫ (uX' ≫ vY') = (uX ≫ vY) ≫ h := by
  calc
    _ = (f ≫ uX') ≫ vY' := (Category.assoc _ _ _).symm
    _ = (uX ≫ g) ≫ vY' := congrArg (fun z => z ≫ vY') h₀
    _ = uX ≫ (g ≫ vY') := Category.assoc _ _ _
    _ = uX ≫ (vY ≫ h) := congrArg (fun z => uX ≫ z) h₁
    _ = _ := (Category.assoc _ _ _).symm

def literalKSecondActualSYAugIso31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
    (Q : Z2.Label F) (a : Affine F) :
    (nativeKSecondToActualSY31 k s hFirst).obj (s.literalSecondK31 Q) ≅
      (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ :=
  literalKSecondBackInSYIso31 k s hFirst Q a ≪≫ actualSYLiteralCoherentIso31 k s Q a

theorem literalKSecondActualSYAug_naturality31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
    (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    (nativeKSecondToActualSY31 k s hFirst).map (literalKSecondArrow31 k s x) ≫
      (literalKSecondActualSYAugIso31 k s hFirst T a).hom =
    (literalKSecondActualSYAugIso31 k s hFirst Q a).hom ≫
      (actualSYReferenceLiteralCokerFunctor31 k s a).map
        (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) :=
  joinLiteralAugSquares31 (literalKSecondBackInSY_naturality31 k s hFirst a x)
    (actualSYLiteralCoherent_naturality31 k s a x)

#print axioms nativeKSecondToActualSY31
#print axioms literalKSecondBackInSY_naturality31
#print axioms actualSYLiteralCoherent_naturality31
#print axioms literalKSecondActualSYAugIso31
#print axioms literalKSecondActualSYAug_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
