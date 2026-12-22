import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaIsoPair21

/-! The positive cone projection of the actual 8833 fixed row, with
the same identified signed A[1], after the same bounded 3226
comparison. This is an equality of the actual degree-zero arrows
to the shifted object, not a general preservation of triangles. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u ua ub uc va vb vc

private theorem fixedThetaRightAlongNaturalIso21
    {D₀ : Type ua} {D₁ : Type ub} {D₂ : Type uc}
    [Category.{va} D₀] [Category.{vb} D₁] [Category.{vc} D₂]
    (L : D₀ ⥤ D₁) (F : D₁ ⥤ D₂) (G : D₀ ⥤ D₂) (η : L ⋙ F ≅ G)
    {C W S A : D₀} (p : W ⟶ S) (q : C ⟶ A)
    (a : L.obj C ≅ L.obj W) (b : L.obj S ≅ L.obj A)
    (h : a.hom ≫ L.map p ≫ b.hom = L.map q) :
    (((η.app C).symm ≪≫ F.mapIso a) ≪≫ η.app W).hom ≫ G.map p ≫
      (((η.app S).symm ≪≫ F.mapIso b) ≪≫ η.app A).hom = G.map q := by
  have hF : F.map a.hom ≫ (L ⋙ F).map p ≫ F.map b.hom = (L ⋙ F).map q := by
    change F.map a.hom ≫ F.map (L.map p) ≫ F.map b.hom = F.map (L.map q)
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  have hp : (L ⋙ F).map p ≫ (η.app S).hom = (η.app W).hom ≫ G.map p :=
    η.hom.naturality p
  have hp' : (η.app W).hom ≫ G.map p ≫ (η.app S).inv = (L ⋙ F).map p := by
    rw [← Category.assoc, ← hp, Category.assoc, (η.app S).hom_inv_id, Category.comp_id]
  have hq : (L ⋙ F).map q ≫ (η.app A).hom = (η.app C).hom ≫ G.map q :=
    η.hom.naturality q
  change (((η.app C).inv ≫ F.map a.hom) ≫ (η.app W).hom) ≫ G.map p ≫
    (((η.app S).inv ≫ F.map b.hom) ≫ (η.app A).hom) = G.map q
  calc
    _ = (η.app C).inv ≫ F.map a.hom ≫
        (((η.app W).hom ≫ G.map p ≫ (η.app S).inv) ≫
          F.map b.hom ≫ (η.app A).hom) := by simp only [Category.assoc]
    _ = (η.app C).inv ≫ ((F.map a.hom ≫ (L ⋙ F).map p ≫ F.map b.hom)) ≫
        (η.app A).hom := by
      rw [hp']
      simp only [Category.assoc]
    _ = (η.app C).inv ≫ (L ⋙ F).map q ≫ (η.app A).hom :=
      congrArg (fun v : (L ⋙ F).obj C ⟶ (L ⋙ F).obj A =>
        (η.app C).inv ≫ v ≫ (η.app A).hom) hF
    _ = (η.app C).inv ≫ ((η.app C).hom ≫ G.map q) :=
      congrArg (fun v : (L ⋙ F).obj C ⟶ G.obj A => (η.app C).inv ≫ v) hq
    _ = _ := by rw [← Category.assoc, (η.app C).inv_hom_id, Category.id_comp]

variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "Lq" => (qAc R ⋙ qPerf31 R)
local notation "Fr" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "B₀" => object (s.entryCok T.down)
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "A₁" => nativeShift31 (object (s.entryCok Q.down)) 1

theorem literalFixedStableRows_actualThetaRightPositive21 [Module.Projective R J'.M] :
    let G := (Th)
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let q : C₀ ⟶ A₁ :=
      ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
    let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let a : G.obj C₀ ≅ G.obj W₀ := d.1
    let b : G.obj S₀ ≅ G.obj A₁ := d.2
    a.hom ≫ G.map p ≫ b.hom = G.map q := by
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let q : C₀ ⟶ A₁ :=
    ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let d := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
  exact fixedThetaRightAlongNaturalIso21 (Lq) (Fr) (Th) η p q d.1.1 d.1.2 d.property.2

#print axioms literalFixedStableRows_actualThetaRightPositive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
