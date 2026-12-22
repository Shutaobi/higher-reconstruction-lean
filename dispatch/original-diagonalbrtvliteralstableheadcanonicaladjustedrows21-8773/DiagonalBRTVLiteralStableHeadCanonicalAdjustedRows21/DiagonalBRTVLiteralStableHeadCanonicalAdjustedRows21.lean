import HigherReconstruction.DiagonalBRTVLiteralNativeAndSuppliedCokerRows21

/-! Use the actual fixed odd factor d of the stable-head difference.
Only the auxiliary J_Q-to-Z leg changes; the canonical Z row, its two
marked maps, and the original g stay put. This is the opposite
(+i_Z d) orientation to re-reading a given g-row at Coker(a). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStableHeadQPerfTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStableHeadQPerfTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStableHeadCanonicalFreeLeg21 (a : (ℒ).ZMap Q T 0)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (s.literalShiftFreeCoh31 Q.down).M →ₗ[R]
      (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M :=
  literalStandardClosedCokerBottomR21 s a +
    (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i).comp d

theorem literalStableHeadCanonicalAdjustedRows21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x))
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :
    (∀ x, (literalNativeClosedCokerBottomSlice21 s a hnz).i (g x) =
       literalStableHeadCanonicalFreeLeg21 s a d (literalShiftInclR31 s Q.down x)) ∧
    (∀ z, (literalNativeClosedCokerBottomSlice21 s a hnz).p
       (literalStableHeadCanonicalFreeLeg21 s a d z) = literalSignedShiftQuotientR21 s Q.down z) := by
  let bot := literalNativeClosedCokerBottomSlice21 s a hnz
  let g₀ := s.onLiteralClosedCoker31 a
  let j := literalShiftInclR31 s Q.down
  let b := literalStandardClosedCokerBottomR21 s a
  let h := literalNativeClosedCokerBottomSlice_reads21 s a hnz
  constructor
  · intro x
    have hdx : g x - g₀ x = d (j x) := LinearMap.congr_fun hd x
    have hh : g x = g₀ x + d (j x) :=
      (sub_eq_iff_eq_add.mp hdx).trans (add_comm _ _)
    change bot.i (g x) = b (j x) + bot.i (d (j x))
    calc
      _ = bot.i (g₀ x + d (j x)) := congrArg bot.i hh
      _ = bot.i (g₀ x) + bot.i (d (j x)) := map_add bot.i _ _
      _ = _ := congrArg (fun y => y + bot.i (d (j x))) (h.1 x)
  · intro z
    change bot.p (b z + bot.i (d z)) = literalSignedShiftQuotientR21 s Q.down z
    rw [map_add, h.2 z, bot.zero (d z), add_zero]

#print axioms literalStableHeadCanonicalFreeLeg21
#print axioms literalStableHeadCanonicalAdjustedRows21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
