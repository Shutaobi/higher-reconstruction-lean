import HigherReconstruction.DiagonalBRTVLiteralStandardCokerFrobeniusQuotient21
import HigherReconstruction.DiagonalBRTVLiteralNativeAndSuppliedCokerRows21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingNaturality21

/-! The exact original standard cone Coker conflation and the exact
signed suspension row of T give the same-source native connecting
square. Specialize the already verified qAc naturality to their
actual middle extension and actual signed-suspension Coker arrow;
do not infer any geometric distinguished triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (a : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) (aAff : Affine F)
local notation "φ₀" => (algebraMap k (P k I))
local notation "J₀" => (s.literalShiftFreeCoh31 T.down)
local notation "S₀" => (s.entryCok (Factor.literalSuspendFactor31 Q.down))
local notation "S₁" => (s.entryCok (Factor.literalSuspendFactor31 T.down))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_frobeniusConnectingQAc21 :
    (qAc R).map (show object S₀ ⟶ object S₁ from
      SYStalk.StalkComplex.morphism (M:=S₀) (N:=S₁)
        (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a))) ≫
      (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₁
        (literalSignedShiftSlice21 s T aAff)).1 =
      (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down) S₀
        (literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor)).1 := by
  let bot : Slice R (s.entryCok T.down).M ((s.entryCok (literalStandardConeOfClosed21 φ₀ a).down)).M (S₀).M :=
    literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor
  let top : Slice R (s.entryCok T.down).M (J₀).M (S₁).M := literalSignedShiftSlice21 s T aAff
  let e := literalStandardClosedCokerFrobeniusExtension21 s a
  let d : (S₀).M →ₗ[R] (S₁).M :=
    s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
  have hi (x : (s.entryCok T.down).M) : e.val (bot.i x) = top.i x := e.property.1 x
  have hq (w : ((s.entryCok (literalStandardConeOfClosed21 φ₀ a).down)).M) : d (bot.p w) = top.p (e.val w) :=
    (literalStandardClosedCokerFrobeniusQuotient21 s a w).symm
  exact literalFixedStableRowsTopConnecting_naturalQAc21 s (Q:=T)
    (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down) J₀ S₀ S₁ bot top e.val hi d hq

#print axioms literalStandardClosedCoker_frobeniusConnectingQAc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
