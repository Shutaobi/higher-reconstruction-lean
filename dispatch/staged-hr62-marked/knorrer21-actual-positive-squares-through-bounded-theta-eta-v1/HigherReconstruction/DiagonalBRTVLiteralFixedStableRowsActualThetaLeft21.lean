import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaIsoPair21

/-! Transport the original 8795 left square along the actual 3226
bounded natural isomorphism, with the exact same Θ cone inclusion
and the exact same supplied ordinary W. -/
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

theorem literalFixedStableRows_actualThetaLeft21 [Module.Projective R J'.M] :
    (Th).map
        (literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) ≫
      (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1.hom =
    (Th).map
      (show B₀ ⟶ W₀ from SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i) := by
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let d := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
  let i : B₀ ⟶ C₀ := literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let j : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
  let ρ : (Lq).obj C₀ ⟶ (Lq).obj W₀ := d.1.1.hom
  have hs : (Lq).map i ≫ ρ = (Lq).map j := d.property.1
  have hm : (Lq ⋙ Fr).map i ≫ (Fr).map ρ = (Lq ⋙ Fr).map j := by
    simpa only [Functor.comp_map, Functor.map_comp] using
      (congrArg (fun u : (Lq).obj B₀ ⟶ (Lq).obj W₀ => (Fr).map u) hs)
  have hi : (Th).map i ≫ (η.app C₀).inv = (η.app B₀).inv ≫ (Lq ⋙ Fr).map i :=
    η.inv.naturality i
  have hj : (Lq ⋙ Fr).map j ≫ (η.app W₀).hom = (η.app B₀).hom ≫ (Th).map j :=
    η.hom.naturality j
  change (Th).map i ≫ (((η.app C₀).inv ≫ (Fr).map ρ) ≫ (η.app W₀).hom) = (Th).map j
  calc
    _ = ((Th).map i ≫ (η.app C₀).inv) ≫ (Fr).map ρ ≫ (η.app W₀).hom := by
      simp only [Category.assoc]
    _ = (η.app B₀).inv ≫ ((Lq ⋙ Fr).map i ≫ (Fr).map ρ) ≫ (η.app W₀).hom := by
      rw [hi]
      simp only [Category.assoc]
    _ = (η.app B₀).inv ≫ (Lq ⋙ Fr).map j ≫ (η.app W₀).hom :=
      congrArg (fun v => (η.app B₀).inv ≫ v ≫ (η.app W₀).hom) hm
    _ = (η.app B₀).inv ≫ ((η.app B₀).hom ≫ (Th).map j) :=
      congrArg (fun v => (η.app B₀).inv ≫ v) hj
    _ = _ := by rw [← Category.assoc, (η.app B₀).inv_hom_id, Category.id_comp]

#print axioms literalFixedStableRows_actualThetaLeft21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
