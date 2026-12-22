import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaRightPositive21
import HigherReconstruction.DiagonalBRTVCWOriginalStalkConePositiveConnectingClass21
import HigherReconstruction.DiagonalEnhancementHom

/-! The actual fixed supplied W connecting square in small SY. The
connecting map on W is the original bottom projection through the same
positive suspension identification and the specified CW shift marker.
This is the connecting-arrow comparison, not geometric distinguishedness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
universe u
variable {R k I : Type u} [CommRing R] [IsLocalRing R] [Field k] [Fintype I] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
variable {Q T : Z2.Label F} (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "SY" => actualSYTable31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "A₀" => object (s.entryCok Q.down)
local notation "B₀" => object (s.entryCok T.down)
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "A₁" => nativeShift31 A₀ 1

theorem literalFixedStableRows_actualThetaConnectingPositive21 [Module.Projective R J'.M] :
    let G := (Th)
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let a : (SY).Hom C₀ W₀ 0 := d.1.hom
    let b : (SY).Hom W₀ A₁ 0 := G.map p ≫ d.2.hom
    let u : (SY).Hom A₁ A₀ 1 := actualCWStalkPositiveShiftClass21 k s hCW (s.entryCok Q.down)
    let δW : (SY).Hom W₀ A₀ 1 := (SY).comp (add_zero (1:ℤ)) u b
    (SY).comp (add_zero (1:ℤ)) δW a =
      actualNativeTestConnectingClass31 (actualCWSmallRawConeTest31 k s hCW f)
        (actualCWSmallRawConeTest_represents31 k s hCW f) := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let q : C₀ ⟶ A₁ :=
    ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (SY).Hom C₀ W₀ 0 := d.1.hom
  let b : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ d.2.hom
  let u : (SY).Hom A₁ A₀ 1 := actualCWStalkPositiveShiftClass21 k s hCW (s.entryCok Q.down)
  let q₀ : (SY).Hom C₀ A₁ 0 := (Th).map q
  let δ : (SY).Hom C₀ A₀ 1 :=
    actualNativeTestConnectingClass31 (actualCWSmallRawConeTest31 k s hCW f)
      (actualCWSmallRawConeTest_represents31 k s hCW f)
  have hq : (SY).comp (zero_add (0:ℤ)) b a = q₀ :=
    literalFixedStableRows_actualThetaRightPositive21 s J' W S' top bot g b' hl hr
  have hδ : δ = (SY).comp (add_zero (1:ℤ)) u q₀ :=
    actualCWSmallStalkConeConnecting_viaPositiveTheta21 k s hCW g
  exact ((SY).reassocH (add_zero (1:ℤ)) (add_zero (1:ℤ)) (zero_add (0:ℤ))
    (add_zero (1:ℤ)) u b a).trans
      ((congrArg (fun z : (SY).Hom C₀ A₁ 0 => (SY).comp (add_zero (1:ℤ)) u z) hq).trans hδ.symm)

#print axioms literalFixedStableRows_actualThetaConnectingPositive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
