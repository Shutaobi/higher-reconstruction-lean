import HigherReconstruction.DiagonalBRTVLiteralStableCokerHeadSignedIncl21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftStableQuotients21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedToOtherRowsR21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedToOtherQuotientR21
import HigherReconstruction.DiagonalBRTVLiteralOtherRowsToStandardClosedCokerR21
import HigherReconstruction.DiagonalBRTVLiteralOtherRowsToStandardClosedQuotientR21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftFixedMiddleRepresentatives21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedThirdRoundtripFactorsR21
import HigherReconstruction.DiagonalBRTVLiteralOtherClosedThirdRoundtripFactorsR21
import HigherReconstruction.DiagonalBRTVFiniteProjectiveFactorStableClassRead21

/-! One fixed pair of comparison maps between the original
Coker and the given alternative ordinary third module.
Their arrows and quotient squares use the same choices, and
the two composites are identities only in stable Hom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
  (mkQ_eq_of_finiteProjectiveFactor21)

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalFixedThirdStableTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalFixedThirdStableTable21 F
local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSameStableHead_closedCokerThirdStableComparison21
    (a : (ℒ).ZMap Q T 0) (aAff : Affine F) (J' W S' : Coh R) [Module.Projective R J'.M]
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (b' : J'.M →ₗ[R] W.M)
    (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
    (hc : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (f₀ : (s.entryCok Q.down).M →ₗ[R] N.M) (f₁ : N.M →ₗ[R] (s.entryCok T.down).M),
        g - s.onLiteralClosedCoker31 a = f₁.comp f₀)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hv : ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x) :
    let J := s.literalShiftFreeCoh31 Q.down
    let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let j := literalShiftInclR31 s Q.down
    let q := literalSignedShiftQuotientR21 s Q.down
    let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
    let b := literalStandardClosedCokerBottomR21 s a
    let p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
    ∃ (d : J.M →ₗ[R] (s.entryCok T.down).M) (u₀ : J.M →ₗ[R] J'.M)
      (α : S.M →ₗ[R] S'.M) (β : S'.M →ₗ[R] S.M)
      (t : S.M →ₗ[R] J.M) (t' : S'.M →ₗ[R] J'.M)
      (m : Z.M →ₗ[R] W.M) (n : W.M →ₗ[R] Z.M),
      g - s.onLiteralClosedCoker31 a = d.comp j ∧
      (∀ x, u₀ (j x) = top.i x) ∧
      (∀ z, α (q z) = top.p (u₀ z)) ∧
      (∀ z, β (top.p z) = q (v₀ z)) ∧
      (∀ z, t (q z) = v₀ (u₀ z) - z) ∧
      (∀ z, t' (top.p z) = u₀ (v₀ z) - z) ∧
      (∀ y, m (i y) = bot.i y) ∧
      (∀ z, m (b z) = b' (u₀ z) - bot.i (d z)) ∧
      (∀ y, n (bot.i y) = i y) ∧
      (∀ z, n (b' z) = b (v₀ z) + i (d (v₀ z))) ∧
      bot.p.comp m = α.comp p ∧ p.comp n = β.comp bot.p ∧
      (sNulls R Z.M Z.M).mkQ (n.comp m) = (sNulls R Z.M Z.M).mkQ LinearMap.id ∧
      (sNulls R W.M W.M).mkQ (m.comp n) = (sNulls R W.M W.M).mkQ LinearMap.id := by
  obtain ⟨d,hd⟩ := literalStableCokerHead_factorsThroughSignedIncl21 s a aAff.nonzerodivisor g hc
  obtain ⟨hJ,u₀,α,β,_,_,hu,hα,hβ,_,_⟩ :=
    literalSignedShift_quotientsInverseModuloMiddles21 s Q aAff J' S' top v₀ hv
  obtain ⟨t,t',ht,ht'⟩ :=
    literalSignedShift_fixedMiddleRepresentatives21 s Q aAff J' S' top u₀ v₀ hu hv
  obtain ⟨m,hm,_⟩ := literalStandardClosedCoker_toOtherRowsR21 s a J' W S' top bot g b' d hd u₀ hu hl
  obtain ⟨n,hn,_⟩ := literalOtherRows_toStandardClosedCokerR21 s a J' W S' top bot g b' hl hr d hd v₀ hv
  have hmQ :=
    literalStandardClosedCoker_toOtherQuotientR21 s a J' W S' top bot b' d u₀ hu α hα hr m hm.1 hm.2
  have hnQ :=
    literalOtherRows_toStandardClosedQuotientR21 s a J' W S' top bot g b' hl hr d v₀ β hβ n hn.1 hn.2
  have hz :=
    literalStandardClosedCoker_roundtripFactorsR21 s a J' W S' bot b' d u₀ v₀ t ht m n hm.1 hm.2 hn.1 hn.2
  have hw :=
    literalOtherRows_roundtripFactorsR21 s a J' W S' top bot g b' hl hr d u₀ v₀ t' ht' m n hm.1 hm.2 hn.1 hn.2
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M := hJ
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  let leg := literalStandardClosedCokerBottomR21 s a + i.comp d
  have hzCl := mkQ_eq_of_finiteProjectiveFactor21 (n.comp m) LinearMap.id (t.comp p) leg hz
  have hwCl := mkQ_eq_of_finiteProjectiveFactor21 (m.comp n) LinearMap.id (t'.comp bot.p) b' hw
  exact ⟨d,u₀,α,β,t,t',m,n,hd,hu,hα,hβ,ht,ht',hm.1,hm.2,hn.1,hn.2,hmQ,hnQ,hzCl,hwCl⟩

#print axioms literalSameStableHead_closedCokerThirdStableComparison21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
