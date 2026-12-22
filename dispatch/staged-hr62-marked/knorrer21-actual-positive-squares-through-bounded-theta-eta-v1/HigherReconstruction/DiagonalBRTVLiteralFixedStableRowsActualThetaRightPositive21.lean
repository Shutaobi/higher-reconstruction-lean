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

universe u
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
    (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1.hom ≫
      (Th).map (show W₀ ⟶ S₀ from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p) ≫
      (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).2.hom =
    (Th).map (ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) := by
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let d := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let q : C₀ ⟶ A₁ := ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let ρ : (Lq).obj C₀ ⟶ (Lq).obj W₀ := d.1.1.hom
  let σ : (Lq).obj S₀ ⟶ (Lq).obj A₁ := d.1.2.hom
  have hs : ρ ≫ (Lq).map p ≫ σ = (Lq).map q := d.property.2
  have hm : (Fr).map ρ ≫ (Lq ⋙ Fr).map p ≫ (Fr).map σ = (Lq ⋙ Fr).map q := by
    simpa only [Functor.comp_map, Functor.map_comp] using
      (congrArg (fun u : (Lq).obj C₀ ⟶ (Lq).obj A₁ => (Fr).map u) hs)
  have hp : (Lq ⋙ Fr).map p ≫ (η.app S₀).hom = (η.app W₀).hom ≫ (Th).map p :=
    η.hom.naturality p
  have hp' : (η.app W₀).hom ≫ (Th).map p ≫ (η.app S₀).inv = (Lq ⋙ Fr).map p := by
    rw [← Category.assoc, ← hp, Category.assoc, (η.app S₀).hom_inv_id, Category.comp_id]
  have hq : (Lq ⋙ Fr).map q ≫ (η.app A₁).hom = (η.app C₀).hom ≫ (Th).map q :=
    η.hom.naturality q
  change (((η.app C₀).inv ≫ (Fr).map ρ) ≫ (η.app W₀).hom) ≫ (Th).map p ≫
      (((η.app S₀).inv ≫ (Fr).map σ) ≫ (η.app A₁).hom) = (Th).map q
  calc
    _ = (η.app C₀).inv ≫ (Fr).map ρ ≫
        (((η.app W₀).hom ≫ (Th).map p ≫ (η.app S₀).inv) ≫
          (Fr).map σ ≫ (η.app A₁).hom) := by simp only [Category.assoc]
    _ = (η.app C₀).inv ≫ ((Fr).map ρ ≫ (Lq ⋙ Fr).map p ≫ (Fr).map σ) ≫
        (η.app A₁).hom := by
      rw [hp']
      simp only [Category.assoc]
    _ = (η.app C₀).inv ≫ (Lq ⋙ Fr).map q ≫ (η.app A₁).hom :=
      congrArg (fun v => (η.app C₀).inv ≫ v ≫ (η.app A₁).hom) hm
    _ = (η.app C₀).inv ≫ ((η.app C₀).hom ≫ (Th).map q) :=
      congrArg (fun v => (η.app C₀).inv ≫ v) hq
    _ = _ := by rw [← Category.assoc, (η.app C₀).inv_hom_id, Category.id_comp]

#print axioms literalFixedStableRows_actualThetaRightPositive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
