import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowConeMap21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftQuotientNatural21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingQAc21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21

/-! The same literal cross-source j-cone map intertwines the existing
native quasi projections by Coker of the same suspended closed arrow.
No assumption that the odd-free map or the Coker arrow is invertible. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 150000

abbrev literalSignedShiftRowQuotientStalkMap21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    object (s.entryCok (Factor.literalSuspendFactor31 Q.down)) ⟶
      object (s.entryCok (Factor.literalSuspendFactor31 T.down)) :=
  SYStalk.StalkComplex.morphism
    (M:=s.entryCok (Factor.literalSuspendFactor31 Q.down))
    (N:=s.entryCok (Factor.literalSuspendFactor31 T.down))
    (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a))

variable [Fintype I]

abbrev literalSignedShiftRowConeQuotient21 (Q : Z2.Label F) (aAff : Affine F) :
    literalSignedShiftRowCone21 s Q ⟶ object (s.entryCok (Factor.literalSuspendFactor31 Q.down)) :=
  literalFixedStableRowsTopStalkProjection21 s (s.literalShiftFreeCoh31 Q.down)
    (s.entryCok (Factor.literalSuspendFactor31 Q.down)) (literalSignedShiftSlice21 s Q aAff)

private theorem literalSignedRowQuotientChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalSignedShiftRowConeMap_quotientNatural21 (aAff : Affine F)
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    literalSignedShiftRowConeMap21 s a ≫ literalSignedShiftRowConeQuotient21 s T aAff =
      literalSignedShiftRowConeQuotient21 s Q aAff ≫ literalSignedShiftRowQuotientStalkMap21 s a := by
  let E := literalSignedShiftRowCone21 s Q
  let E' := literalSignedShiftRowCone21 s T
  let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let S' := s.entryCok (Factor.literalSuspendFactor31 T.down)
  let K : Chain E.cochain E'.cochain := literalSignedShiftRowConeMap21 s a
  let ε : Chain E.cochain (object S).cochain := literalSignedShiftRowConeQuotient21 s Q aAff
  let ε' : Chain E'.cochain (object S').cochain := literalSignedShiftRowConeQuotient21 s T aAff
  let w : Chain (object S).cochain (object S').cochain := literalSignedShiftRowQuotientStalkMap21 s a
  change Chain.comp ε' K = Chain.comp w ε
  apply literalSignedRowQuotientChain_ext21
  intro n y
  by_cases hn : n = 0
  · subst n
    rcases y with ⟨z,x⟩
    let A := s.entryCok Q.down
    let B := s.entryCok T.down
    let g : Chain (object A).cochain (object B).cochain :=
      SYStalk.StalkComplex.morphism (M:=A) (N:=B) (s.onLiteralClosedCoker31 a)
    have hk : K.app 0 (z,x) =
      (literalClosedOddFreeShiftMapR21 s a z,g.app (0+1) x) :=
      literalSignedShiftRowConeMap_app21 s a 0 z x
    change ε'.app 0 (K.app 0 (z,x)) = w.app 0 (ε.app 0 (z,x))
    rw [hk]
    change literalSignedShiftQuotientR21 s T.down (literalClosedOddFreeShiftMapR21 s a z) =
      s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
        (literalSignedShiftQuotientR21 s Q.down z)
    exact literalSignedShiftQuotient_closedOddMap_natural21 s a z
  · exact @Subsingleton.elim ((object S').cochain.X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial S' n hn) _ _

#print axioms literalSignedShiftRowConeMap_quotientNatural21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
