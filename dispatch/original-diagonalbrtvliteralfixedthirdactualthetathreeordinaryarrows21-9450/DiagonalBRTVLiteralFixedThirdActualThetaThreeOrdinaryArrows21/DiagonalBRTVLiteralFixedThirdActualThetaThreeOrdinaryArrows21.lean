import HigherReconstruction.DiagonalBRTVLiteralFixedStableHeadActualTheta21
import HigherReconstruction.DiagonalBRTVLiteralFixedThirdLeftActualTheta21
import HigherReconstruction.DiagonalBRTVLiteralSameStableHeadFixedActualThetaThirdIso21
import HigherReconstruction.DiagonalBRTVLiteralFixedThirdActualThetaPositiveConnector21

/-! The actual three *ordinary* arrows on the two fixed sequences.
The middle isomorphism is represented by the same m of the one 8304
packet, and the other vertices are identical, including the exact
native shift endpoint. This is not a Triangle or a Dist structure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F} (aAff : Affine F)
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
local notation "φ₀" => (algebraMap k (P k I))
local notation "FreeCoh" => s.literalShiftFreeCoh31 Q.down
local notation "QuotCoh" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "HeadCoh" => s.entryCok Q.down
local notation "MiddleCoh" => s.entryCok T.down
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

def literalFixedThirdActualThetaThreeOrdinaryArrows21 [Module.Projective R J'.M]
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (d : (FreeCoh).M →ₗ[R] (MiddleCoh).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down))
    (u₀ : (FreeCoh).M →ₗ[R] J'.M)
    (hu : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (α : (QuotCoh).M →ₗ[R] S'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z))
    (hp : bot.p.comp m = α.comp (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let G := (Th)
    let f : object HeadCoh ⟶ object MiddleCoh := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=MiddleCoh) g
    let fa : object HeadCoh ⟶ object MiddleCoh :=
      SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=MiddleCoh) (s.onLiteralClosedCoker31 a)
    let iz : object MiddleCoh ⟶ object Z := SYStalk.StalkComplex.morphism (M:=MiddleCoh) (N:=Z)
      (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)
    let iw : object MiddleCoh ⟶ object W := SYStalk.StalkComplex.morphism (M:=MiddleCoh) (N:=W) bot.i
    let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    let pz : object Z ⟶ object QuotCoh := SYStalk.StalkComplex.morphism (M:=Z) (N:=QuotCoh)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
    let pw : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let bW := (literalFixedStableRowsActualThetaIsoPair21 s (Q:=Q) (T:=T)
      J' W S' top bot g b' hl hr).2
    let bZ := literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff
    {e : G.obj (object Z) ≅ G.obj (object W) //
      e.hom = G.map μ ∧ G.map f = G.map fa ∧
      G.map iz ≫ e.hom = G.map iw ∧
      e.hom ≫ G.map pw ≫ bW.hom = G.map pz ≫ bZ.hom} := by
  intro Z G f fa iz iw μ pz pw bW bZ
  let e := literalSameStableHeadFixedActualThetaThirdIso21 s (Q:=Q) (T:=T)
    aAff J' W S' top bot g b' hl hr a d hd u₀ hu m hmi hmb α hα
  refine ⟨e.1,e.2,?_,?_,?_⟩
  · exact literalFixedStableHead_actualTheta_eq21 s (Q:=Q) (T:=T) a g d hd
  · have h : G.map iz ≫ G.map μ = G.map iw :=
      literalFixedThird_leftActualTheta21 s (Q:=Q) (T:=T) a W S' bot m hmi
    exact (congrArg (fun p : G.obj (object Z) ⟶ G.obj (object W) => G.map iz ≫ p) e.2).trans h
  · have h : G.map μ ≫ G.map pw ≫ bW.hom = G.map pz ≫ bZ.hom :=
      literalFixedThird_actualThetaPositiveConnector21 s (Q:=Q) (T:=T)
        aAff J' W S' top bot g b' hl hr a u₀ hu α hα m hp
    exact (congrArg (fun p : G.obj (object Z) ⟶ G.obj (object W) => p ≫ G.map pw ≫ bW.hom)
      e.2).trans h

#print axioms literalFixedThirdActualThetaThreeOrdinaryArrows21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
