import HigherReconstruction.DiagonalBRTVLiteralOriginalStableCokerMatch21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedTargetMatch21
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31
import HigherReconstruction.DiagonalBRTVAffine

/-! Same-first reverse bridge from actual representatives of a stable
isomorphism of third vertices. The native target is the prescribed
original label W and the first arrow stays the literal closed a.
The geometric source of the stable isomorphism is a separate named
triangulated fact. Its two stable inverse laws are used on one pair
of representatives, not on unrelated retractions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T W : Z2.Label F}
private abbrev literalStandardClosedStableTargetTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedStableTargetTable21 F
variable (a : (ℒ).ZMap Q T 0)
local notation "Zₐ" => literalStandardConeOfClosed21 φ₀ a
local notation "tₐ" => literalStandardTestOfClosed21 φ₀ a
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalStandardClosed_hasConeOfStableCokerTargetInverse21
    (aAff : Affine F)
    (i : (s.entryCok (Zₐ).down).M →ₗ[R] (s.entryCok W.down).M)
    (p : (s.entryCok W.down).M →ₗ[R] (s.entryCok (Zₐ).down).M)
    (hi : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (l : (s.entryCok (Zₐ).down).M →ₗ[R] N.M)
        (r : N.M →ₗ[R] (s.entryCok (Zₐ).down).M),
        p.comp i - LinearMap.id = r.comp l)
    (hp : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (l : (s.entryCok W.down).M →ₗ[R] N.M)
        (r : N.M →ₗ[R] (s.entryCok W.down).M),
        i.comp p - LinearMap.id = r.comp l) :
    ∃ m : (ℒ).Match (Zₐ) W,
      s.onLiteralClosedCoker31 m.f = i ∧
      s.onLiteralClosedCoker31 m.g = p ∧
      s.onLiteralClosedCoker31 ((tₐ).postMatchTarget31 m).i =
        i.comp (s.onLiteralClosedCoker31 (tₐ).i) ∧
      Table.HasCone a W := by
  obtain ⟨m,hmf,hmg⟩ :=
    s.literalOriginalStableCokerInverseRepresentatives_match21
      (Q:=(Zₐ)) (T:=W) aAff.nonzerodivisor i p hi hp
  have hr : s.onLiteralClosedCoker31 ((tₐ).postMatchTarget31 m).i =
      i.comp (s.onLiteralClosedCoker31 (tₐ).i) :=
    (s.onLiteralClosedCoker_comp31 m.f (tₐ).i).trans
      (congrArg
        (fun q : (s.entryCok (Zₐ).down).M →ₗ[R] (s.entryCok W.down).M =>
          q.comp (s.onLiteralClosedCoker31 (tₐ).i)) hmf)
  exact ⟨m,hmf,hmg,hr,literalStandardClosed_hasConeAtMatchedTarget21 φ₀ a m⟩

#print axioms literalStandardClosed_hasConeOfStableCokerTargetInverse21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
