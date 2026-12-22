import HigherReconstruction.DiagonalBRTVLiteralCokerGrSplitZero21
import HigherReconstruction.DiagonalEnhancementAction

/-! Lift the actual two representatives of an isomorphism in stable
Coker to a single native Match on the same two literal labels.
The same closed lifts witness both inverse equations. No triangulation,
new cone, change of ring, or choice of another Coker is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOriginalStableCokerMatchTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalOriginalStableCokerMatchTable21 F
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalOriginalStableCokerInverseRepresentatives_match21
    (hnz : Function.Injective (fun a : P k I => F*a))
    (i : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (p : (s.entryCok T.down).M →ₗ[R] (s.entryCok Q.down).M)
    (hi : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (l : (s.entryCok Q.down).M →ₗ[R] N.M) (r : N.M →ₗ[R] (s.entryCok Q.down).M),
        p.comp i - LinearMap.id = r.comp l)
    (hp : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (l : (s.entryCok T.down).M →ₗ[R] N.M) (r : N.M →ₗ[R] (s.entryCok T.down).M),
        i.comp p - LinearMap.id = r.comp l) :
    ∃ m : (ℒ).Match Q T, s.onLiteralClosedCoker31 m.f = i ∧
                         s.onLiteralClosedCoker31 m.g = p := by
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 hnz i
  obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 hnz p
  have hxy : (ℒ).comp (zero_add (0:ℤ)) (Table.degreeZero y) (Table.degreeZero x) =
      (ℒ).ident Q := by
    apply (s.literalClosedCokerRetract_iff21 x y hnz).mpr
    rw [hy,hx]
    exact hi
  have hyx : (ℒ).comp (zero_add (0:ℤ)) (Table.degreeZero x) (Table.degreeZero y) =
      (ℒ).ident T := by
    apply (s.literalClosedCokerRetract_iff21 y x hnz).mpr
    rw [hx,hy]
    exact hp
  exact ⟨⟨x,y,hxy,hyx⟩,hx,hy⟩

#print axioms literalOriginalStableCokerInverseRepresentatives_match21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
