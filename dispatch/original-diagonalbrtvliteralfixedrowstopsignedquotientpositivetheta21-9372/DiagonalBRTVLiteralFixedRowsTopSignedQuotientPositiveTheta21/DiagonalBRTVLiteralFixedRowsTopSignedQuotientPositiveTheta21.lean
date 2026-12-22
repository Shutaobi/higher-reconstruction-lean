import HigherReconstruction.DiagonalBRTVLiteralFixedTopSignedQuotientPositiveQPerf21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaIsoPair21

/-! Read the same old S' part of the actual fixed-W pair, without
choosing a different third module or a different top comparison.
The comparison on the right is the literal signed top transported
by exactly the same 3226 eta. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u ua ub uc va vb vc

private theorem literalFixedOldTopAlongEta21
    {D₀ : Type ua} {D₁ : Type ub} {D₂ : Type uc}
    [Category.{va} D₀] [Category.{vb} D₁] [Category.{vc} D₂]
    (L : D₀ ⥤ D₁) (E : D₁ ⥤ D₂) (G : D₀ ⥤ D₂) (η : L ⋙ E ≅ G)
    {S T X : D₀} (w : S ⟶ T)
    (a : L.obj S ≅ L.obj X) (b : L.obj T ≅ L.obj X)
    (h : L.map w ≫ b.hom = a.hom) :
    G.map w ≫ (((η.app T).symm ≪≫ E.mapIso b) ≪≫ η.app X).hom =
      (((η.app S).symm ≪≫ E.mapIso a) ≪≫ η.app X).hom := by
  have he : (L ⋙ E).map w ≫ E.map b.hom = E.map a.hom := by
    change E.map (L.map w) ≫ E.map b.hom = E.map a.hom
    rw [← Functor.map_comp, h]
  have hw : G.map w ≫ (η.app T).inv = (η.app S).inv ≫ (L ⋙ E).map w :=
    η.inv.naturality w
  change G.map w ≫ (((η.app T).inv ≫ E.map b.hom) ≫ (η.app X).hom) =
    ((η.app S).inv ≫ E.map a.hom) ≫ (η.app X).hom
  calc
    _ = (G.map w ≫ (η.app T).inv) ≫ E.map b.hom ≫ (η.app X).hom := by
      simp only [Category.assoc]
    _ = (η.app S).inv ≫ ((L ⋙ E).map w ≫ E.map b.hom) ≫ (η.app X).hom := by
      rw [hw]
      simp only [Category.assoc]
    _ = (η.app S).inv ≫ E.map a.hom ≫ (η.app X).hom :=
      congrArg (fun z : (L ⋙ E).obj S ⟶ (L ⋙ E).obj X =>
        (η.app S).inv ≫ z ≫ (η.app X).hom) he
    _ = _ := (Category.assoc _ _ _).symm

variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F} (aAff : Affine F)
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
local notation "A" => s.entryCok Q.down
local notation "J" => s.literalShiftFreeCoh31 Q.down
local notation "S" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "Lq" => (qAc R ⋙ qPerf31 R)
local notation "Fr" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem literalFixedRows_topSignedQuotient_positiveTheta21 [Module.Projective R J'.M]
    (u₀ : (J).M →ₗ[R] J'.M)
    (hᵢ : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (α : (S).M →ₗ[R] S'.M)
    (hₚ : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z)) :
    letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
    let G := (Th)
    let f : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
    let X := nativeShift31 (object A) 1
    let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
    let d := literalFixedStableRowsActualThetaIsoPair21 s (Q:=Q) (T:=T) J' W S' top bot g b' hl hr
    let b := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
    G.map f ≫ d.2.hom = (((η.app (object S)).symm ≪≫ (Fr).mapIso b) ≪≫ η.app X).hom := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  let f : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let a := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
  let b := literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S' top
  have h : (Lq).map f ≫ b.hom = a.hom :=
    literalFixedTopSignedQuotient_positiveQPerf21 s Q aAff J' S' top u₀ hᵢ α hₚ
  exact literalFixedOldTopAlongEta21 Lq Fr Th η f a b h

#print axioms literalFixedRows_topSignedQuotient_positiveTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
