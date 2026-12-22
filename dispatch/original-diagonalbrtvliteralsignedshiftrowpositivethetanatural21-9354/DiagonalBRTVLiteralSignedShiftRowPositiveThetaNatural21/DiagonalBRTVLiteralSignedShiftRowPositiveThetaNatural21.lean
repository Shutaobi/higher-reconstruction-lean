import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowPositiveQPerfNatural21
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31

/-! Conjugate the positive suspension isomorphism for the exact original
signed free-middle row by the actual 3226 natural isomorphism. Its
naturality uses the same two ordinary stalk maps already proved to
commute, not an independently chosen shifted representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u ua ub uc va vb vc

private theorem literalSignedShiftSquareAlongThetaIso21
    {D₀ : Type ua} {D₁ : Type ub} {D₂ : Type uc}
    [Category.{va} D₀] [Category.{vb} D₁] [Category.{vc} D₂]
    (L : D₀ ⥤ D₁) (E : D₁ ⥤ D₂) (G : D₀ ⥤ D₂) (η : L ⋙ E ≅ G)
    {S T X Y : D₀} (w : S ⟶ T) (v : X ⟶ Y)
    (a : L.obj S ≅ L.obj X) (b : L.obj T ≅ L.obj Y)
    (h : L.map w ≫ b.hom = a.hom ≫ L.map v) :
    G.map w ≫ (((η.app T).symm ≪≫ E.mapIso b) ≪≫ η.app Y).hom =
      (((η.app S).symm ≪≫ E.mapIso a) ≪≫ η.app X).hom ≫ G.map v := by
  have he : (L ⋙ E).map w ≫ E.map b.hom = E.map a.hom ≫ (L ⋙ E).map v := by
    change E.map (L.map w) ≫ E.map b.hom = E.map a.hom ≫ E.map (L.map v)
    calc
      _ = E.map (L.map w ≫ b.hom) := (Functor.map_comp E (L.map w) b.hom).symm
      _ = E.map (a.hom ≫ L.map v) := congrArg (fun z : L.obj S ⟶ L.obj Y => E.map z) h
      _ = _ := Functor.map_comp E a.hom (L.map v)
  have hw : G.map w ≫ (η.app T).inv = (η.app S).inv ≫ (L ⋙ E).map w :=
    η.inv.naturality w
  have hv : (L ⋙ E).map v ≫ (η.app Y).hom = (η.app X).hom ≫ G.map v :=
    η.hom.naturality v
  change G.map w ≫ (((η.app T).inv ≫ E.map b.hom) ≫ (η.app Y).hom) =
      (((η.app S).inv ≫ E.map a.hom) ≫ (η.app X).hom) ≫ G.map v
  calc
    _ = (G.map w ≫ (η.app T).inv) ≫ E.map b.hom ≫ (η.app Y).hom := by
      simp only [Category.assoc]
    _ = (η.app S).inv ≫ ((L ⋙ E).map w ≫ E.map b.hom) ≫ (η.app Y).hom := by
      rw [hw]
      simp only [Category.assoc]
    _ = (η.app S).inv ≫ (E.map a.hom ≫ (L ⋙ E).map v) ≫ (η.app Y).hom :=
      congrArg (fun z : (L ⋙ E).obj S ⟶ (L ⋙ E).obj Y =>
        (η.app S).inv ≫ z ≫ (η.app Y).hom) he
    _ = (η.app S).inv ≫ E.map a.hom ≫ ((L ⋙ E).map v ≫ (η.app Y).hom) := by
      simp only [Category.assoc]
    _ = (η.app S).inv ≫ E.map a.hom ≫ ((η.app X).hom ≫ G.map v) :=
      congrArg (fun z : (L ⋙ E).obj X ⟶ G.obj Y =>
        (η.app S).inv ≫ E.map a.hom ≫ z) hv
    _ = _ := by simp only [Category.assoc]

variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
local notation "Lq" => (qAc R ⋙ qPerf31 R)
local notation "Fr" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
private abbrev thetaSignedRowQuotientStalk21 (U : Z2.Label F) : BoundedCoh R :=
  object (s.entryCok (Factor.literalSuspendFactor31 U.down))

private abbrev thetaSignedRowShiftedStalk21 (U : Z2.Label F) : BoundedCoh R :=
  nativeShift31 (object (s.entryCok U.down)) 1

local notation "SQ" => thetaSignedRowQuotientStalk21 s Q
local notation "ST" => thetaSignedRowQuotientStalk21 s T
local notation "XQ" => thetaSignedRowShiftedStalk21 s Q
local notation "XT" => thetaSignedRowShiftedStalk21 s T

def literalSignedShiftRowPositiveThetaSuspensionIso21 (Q : Z2.Label F) (aAff : Affine F) :
    (Th).obj (thetaSignedRowQuotientStalk21 s Q) ≅
      (Th).obj (thetaSignedRowShiftedStalk21 s Q) := by
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M :=
    literalShiftFreeCoh_projective21 s Q.down
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let S := thetaSignedRowQuotientStalk21 s Q
  let X := thetaSignedRowShiftedStalk21 s Q
  let d : (Lq).obj S ≅ (Lq).obj X := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
  exact ((η.app S).symm ≪≫ (Fr).mapIso d) ≪≫ η.app X

theorem literalSignedShiftRowPositive_naturalTheta21 (aAff : Affine F)
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    let G := (Th)
    let w : SQ ⟶ ST := literalSignedShiftRowQuotientStalkMap21 s a
    let v : XQ ⟶ XT := literalSignedShiftRowStalkMapOne21 s a
    G.map w ≫ (literalSignedShiftRowPositiveThetaSuspensionIso21 s T aAff).hom =
      (literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff).hom ≫ G.map v := by
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M :=
    literalShiftFreeCoh_projective21 s Q.down
  letI : Module.Projective R (s.literalShiftFreeCoh31 T.down).M :=
    literalShiftFreeCoh_projective21 s T.down
  let w : SQ ⟶ ST := literalSignedShiftRowQuotientStalkMap21 s a
  let v : XQ ⟶ XT := literalSignedShiftRowStalkMapOne21 s a
  let bQ : (Lq).obj (SQ) ≅ (Lq).obj (XQ) := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
  let bT : (Lq).obj (ST) ≅ (Lq).obj (XT) := literalSignedShiftRowPositiveSuspensionIso21 s T aAff
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  have h : (Lq).map w ≫ bT.hom = bQ.hom ≫ (Lq).map v :=
    literalSignedShiftRowPositive_naturalQPerf21 s aAff a
  exact literalSignedShiftSquareAlongThetaIso21 Lq Fr Th η w v bQ bT h

#print axioms literalSignedShiftRowPositiveThetaSuspensionIso21
#print axioms literalSignedShiftRowPositive_naturalTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
