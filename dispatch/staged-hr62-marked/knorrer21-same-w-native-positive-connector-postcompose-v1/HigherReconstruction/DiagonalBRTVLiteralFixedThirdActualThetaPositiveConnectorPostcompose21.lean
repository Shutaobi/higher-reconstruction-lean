import HigherReconstruction.DiagonalBRTVLiteralFixedThirdActualThetaPositiveConnector21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveSmall21
import HigherReconstruction.DiagonalEnhancementHom

/-! Postcompose the actual 9390 right square by the one original
 positive degree-one marker \(u_A\). The fixed third comparison m and
 the supplied top quotient α are exactly those of 8304. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
variable {Q T : Z2.Label F} (aAff : Affine F)
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
local notation "φ₀" => (algebraMap k (P k I))
local notation "QuotCoh" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "FreeCoh" => s.literalShiftFreeCoh31 Q.down
local notation "A₀" => object (s.entryCok Q.down)
local notation "A₁" => nativeShift31 A₀ 1
local notation "SY" => actualSYTable31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem literalFixedThird_actualThetaPositiveConnectorPostcompose21 [Module.Projective R J'.M]
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (u₀ : (FreeCoh).M →ₗ[R] J'.M)
    (hᵢ : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (α : (QuotCoh).M →ₗ[R] S'.M)
    (hₚ : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z))
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hp : bot.p.comp m = α.comp (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    let pw : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let pz : object Z ⟶ object QuotCoh := SYStalk.StalkComplex.morphism (M:=Z) (N:=QuotCoh)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
    let r := literalFixedStableRowsActualThetaIsoPair21 s (Q:=Q) (T:=T) J' W S' top bot g b' hl hr
    let bW : (SY).Hom (object W) A₁ 0 := (Th).map pw ≫ r.2.hom
    let bZ : (SY).Hom (object Z) A₁ 0 :=
      (Th).map pz ≫ (literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff).hom
    let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
    (SY).comp (add_zero (1:ℤ)) ((SY).comp (add_zero (1:ℤ)) u bW) ((Th).map μ) =
      (SY).comp (add_zero (1:ℤ)) u bZ := by
  intro Z μ pw pz r bW bZ u
  let μ₀ : (SY).Hom (object Z) (object W) 0 := (Th).map μ
  have h : (SY).comp (zero_add (0:ℤ)) bW μ₀ = bZ :=
    literalFixedThird_actualThetaPositiveConnector21 s (Q:=Q) (T:=T)
      aAff J' W S' top bot g b' hl hr a u₀ hᵢ α hₚ m hp
  exact ((SY).reassocH (add_zero (1:ℤ)) (add_zero (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
    u bW μ₀).trans (congrArg (fun v : (SY).Hom (object Z) A₁ 0 =>
      (SY).comp (add_zero (1:ℤ)) u v) h)

#print axioms literalFixedThird_actualThetaPositiveConnectorPostcompose21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
