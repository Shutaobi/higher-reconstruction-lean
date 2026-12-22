import HigherReconstruction.DiagonalBRTVLiteralFixedThirdOtherRoundtripActualTheta21
import HigherReconstruction.DiagonalBRTVLiteralSameStableHeadFixedActualThetaThirdIso21

/-! Compare the inverse of the actual Θ iso with the same supplied n.
One actual W-side round trip suffices, so no inverse is chosen anew. -/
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
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem literalFixedThirdActualTheta_inv_eq_supplied21 [Module.Projective R J'.M]
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (d : (FreeCoh).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down))
    (u₀ : (FreeCoh).M →ₗ[R] J'.M)
    (hu : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (v₀ : J'.M →ₗ[R] (FreeCoh).M)
    (t' : S'.M →ₗ[R] J'.M) (ht' : ∀ z, t' (top.p z) = u₀ (v₀ z) - z)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (n : W.M →ₗ[R] (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (hni : ∀ y, n (bot.i y) = s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y)
    (hnb : ∀ z, n (b' z) =
      literalStandardClosedCokerBottomR21 s a (v₀ z) +
        s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i (d (v₀ z)))
    (α : (QuotCoh).M →ₗ[R] S'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z)) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let ν : object W ⟶ object Z := SYStalk.StalkComplex.morphism (M:=W) (N:=Z) n
    let e := literalSameStableHeadFixedActualThetaThirdIso21 s (Q:=Q) (T:=T)
      aAff J' W S' top bot g b' hl hr a d hd u₀ hu m hmi hmb α hα
    e.1.inv = (Th).map ν := by
  intro Z ν e
  let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
  have hn : (Th).map ν ≫ (Th).map μ = 𝟙 ((Th).obj (object W)) :=
    literalFixedThird_otherRoundtripActualTheta21 s (Q:=Q) (T:=T)
      J' W S' top bot g b' hl hr a d u₀ v₀ t' ht' m n hmi hmb hni hnb
  have he : (Th).map ν ≫ e.1.hom = 𝟙 ((Th).obj (object W)) :=
    (congrArg (fun v : (Th).obj (object Z) ⟶ (Th).obj (object W) => (Th).map ν ≫ v) e.2).trans hn
  symm
  calc
    _ = (Th).map ν ≫ 𝟙 ((Th).obj (object Z)) := (Category.comp_id _).symm
    _ = (Th).map ν ≫ (e.1.hom ≫ e.1.inv) :=
      (congrArg (fun v : (Th).obj (object Z) ⟶ (Th).obj (object Z) =>
        (Th).map ν ≫ v) e.1.hom_inv_id).symm
    _ = ((Th).map ν ≫ e.1.hom) ≫ e.1.inv := (Category.assoc _ _ _).symm
    _ = 𝟙 ((Th).obj (object W)) ≫ e.1.inv :=
      congrArg (fun v : (Th).obj (object W) ⟶ (Th).obj (object W) => v ≫ e.1.inv) he
    _ = _ := Category.id_comp _

#print axioms literalFixedThirdActualTheta_inv_eq_supplied21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
