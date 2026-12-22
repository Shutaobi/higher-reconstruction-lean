import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaIsoPair21

/-! Transport the original 8795 left square along the actual 3226
bounded natural isomorphism, with the exact same Θ cone inclusion
and the exact same supplied ordinary W. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u ua ub uc va vb vc

private theorem fixedThetaLeftAlongNaturalIso21
    {D₀ : Type ua} {D₁ : Type ub} {D₂ : Type uc}
    [Category.{va} D₀] [Category.{vb} D₁] [Category.{vc} D₂]
    (L : D₀ ⥤ D₁) (F : D₁ ⥤ D₂) (G : D₀ ⥤ D₂) (η : L ⋙ F ≅ G)
    {B C W : D₀} (i : B ⟶ C) (j : B ⟶ W) (a : L.obj C ≅ L.obj W)
    (h : L.map i ≫ a.hom = L.map j) :
    G.map i ≫ (((η.app C).symm ≪≫ F.mapIso a) ≪≫ η.app W).hom = G.map j := by
  have hF : (L ⋙ F).map i ≫ F.map a.hom = (L ⋙ F).map j := by
    change F.map (L.map i) ≫ F.map a.hom = F.map (L.map j)
    rw [← Functor.map_comp, h]
  have hi : G.map i ≫ (η.app C).inv = (η.app B).inv ≫ (L ⋙ F).map i :=
    η.inv.naturality i
  have hj : (L ⋙ F).map j ≫ (η.app W).hom = (η.app B).hom ≫ G.map j :=
    η.hom.naturality j
  change G.map i ≫ (((η.app C).inv ≫ F.map a.hom) ≫ (η.app W).hom) = G.map j
  calc
    _ = (G.map i ≫ (η.app C).inv) ≫ F.map a.hom ≫ (η.app W).hom := by
      simp only [Category.assoc]
    _ = (η.app B).inv ≫ ((L ⋙ F).map i ≫ F.map a.hom) ≫ (η.app W).hom := by
      rw [hi]
      simp only [Category.assoc]
    _ = (η.app B).inv ≫ (L ⋙ F).map j ≫ (η.app W).hom :=
      congrArg (fun v : (L ⋙ F).obj B ⟶ (L ⋙ F).obj W =>
        (η.app B).inv ≫ v ≫ (η.app W).hom) hF
    _ = (η.app B).inv ≫ ((η.app B).hom ≫ G.map j) :=
      congrArg (fun v : (L ⋙ F).obj B ⟶ G.obj W => (η.app B).inv ≫ v) hj
    _ = _ := by rw [← Category.assoc, (η.app B).inv_hom_id, Category.id_comp]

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

theorem literalFixedStableRows_actualThetaLeft21 [Module.Projective R J'.M] :
    let G := (Th)
    let i : B₀ ⟶ C₀ :=
      literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
    let j : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
    let a : G.obj C₀ ≅ G.obj W₀ :=
      (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1
    G.map i ≫ a.hom = G.map j := by
  let i : B₀ ⟶ C₀ :=
    literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let j : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let d := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
  exact fixedThetaLeftAlongNaturalIso21 (Lq) (Fr) (Th) η i j d.1.1 d.property.1

#print axioms literalFixedStableRows_actualThetaLeft21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
