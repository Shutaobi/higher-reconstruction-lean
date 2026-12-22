import HigherReconstruction.DiagonalBRTVLiteralOtherClosedThirdRoundtripFactorsR21
import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31

/-! On the actual supplied W, the same t' and opposite leg from 8304
 prove a round-trip defect through its own actual projective J'.
 This uses the native projective stalk contraction in the same Θ,
 not an inverse chosen in an abstract stable model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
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
local notation "φ₀" => (algebraMap k (P k I))
local notation "FreeCoh" => s.literalShiftFreeCoh31 Q.down
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

include hl hr in
theorem literalFixedThird_otherRoundtripActualTheta21 [Module.Projective R J'.M]
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (d : (FreeCoh).M →ₗ[R] (s.entryCok T.down).M)
    (u₀ : (FreeCoh).M →ₗ[R] J'.M) (v₀ : J'.M →ₗ[R] (FreeCoh).M)
    (t' : S'.M →ₗ[R] J'.M) (ht' : ∀ z, t' (top.p z) = u₀ (v₀ z) - z)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (n : W.M →ₗ[R] (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (hni : ∀ y, n (bot.i y) = s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y)
    (hnb : ∀ z, n (b' z) =
      literalStandardClosedCokerBottomR21 s a (v₀ z) +
        s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i (d (v₀ z))) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let G := (Th)
    let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    let ν : object W ⟶ object Z := SYStalk.StalkComplex.morphism (M:=W) (N:=Z) n
    G.map ν ≫ G.map μ = 𝟙 (G.obj (object W)) := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let D := actualSYReferenceSingularity31 k (R:=R)
  let Fw := D.coh.fromMap (M:=W) (N:=W)
  have h : m.comp n - LinearMap.id = b'.comp (t'.comp bot.p) :=
    literalOtherRows_roundtripFactorsR21 s (Q:=Q) (T:=T)
      a J' W S' top bot g b' hl hr d u₀ v₀ t' ht' m n hmi hmb hni hnb
  have hz : Fw (b'.comp (t'.comp bot.p)) = 0 :=
    actualSYReference_factorProjective_zero31 k (A:=W) (B:=W) (P:=J') (t'.comp bot.p) b'
  have he : Fw (m.comp n) = Fw (LinearMap.id : W.M →ₗ[R] W.M) := by
    apply sub_eq_zero.mp
    rw [← map_sub, h]
    exact hz
  change D.model.dg.comp (zero_add (0:ℤ)) (D.coh.fromMap (M:=Z) (N:=W) m)
    (D.coh.fromMap (M:=W) (N:=Z) n) = D.model.dg.ident (D.coh.atModule W)
  calc
    _ = Fw (m.comp n) := (D.coh.mul (M:=W) (N:=Z) (T:=W) n m).symm
    _ = Fw (LinearMap.id : W.M →ₗ[R] W.M) := he
    _ = _ := by
      change D.coh.fromMap (M:=W) (N:=W) LinearMap.id = D.model.dg.ident (D.coh.atModule W)
      rw [D.coh.one]

#print axioms literalFixedThird_otherRoundtripActualTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
