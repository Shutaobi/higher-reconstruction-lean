import HigherReconstruction.DiagonalSelectedTwRescaleCok
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVInputs

/-! Arrow naturality for the existing genuine coefficient-change
dg functor on literal parity matrices. Both modules use the original
common R-action; the closed arrow is the actual rows map. This compares
the internal rescale step, not the independently given Orlov route. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open DiagonalClasses (onCycles)
open scoped Classical BigOperators
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
  {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
  (a : Lift s t)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

variable {Q T : Label F}
local notation "LT₀" => (ordinary F).model.dg
local notation "LT₁" => (ordinary G).model.dg
local notation "φ₀" => algebraMap k (P k I)
local notation "φ₁" => algebraMap k (P k J)

def rescaleClosedEntry31 (x : (LT₀).ZMap Q T 0) : (LT₁).ZMap (a.image Q) (a.image T) 0 :=
  onCycles (a.functor.arrow.f Q T) 0 x

theorem rescaleClosedEntry_even31 (x : (LT₀).ZMap Q T 0) (z : Q.down.size.part (P k I) 0) :
    a.onPart T.down.size 0 (Z2.literalZeroBlock31 φ₀ x.val 0 z) =
      Z2.literalZeroBlock31 φ₁ (a.rescaleClosedEntry31 x).val 0 (a.onPart Q.down.size 0 z) := by
  apply Subtype.ext
  funext i
  change a.coefficient 0 (∑ j, Z2.raw φ₀ x.val i j * z.val j) =
    ∑ j, a.coefficient 0 (Z2.raw φ₀ x.val i j) * a.coefficient 0 (z.val j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => a.mul_coeff (zero_add (0:ℤ)) _ _

theorem rescaleEntryIso_mk31 (V : Factor (P k I) F) (z : V.size.part (P k I) 0) :
    a.entryIso V ((LinearMap.range V.d₁).mkQ z) =
      (LinearMap.range (a.factor V).d₁).mkQ (a.onPart V.size 0 z) :=
  a.onCok_mk V z

theorem rescaleEntryCoker_naturality31 (x : (LT₀).ZMap Q T 0) :
    (a.entryIso T.down).toLinearMap.comp (s.onLiteralClosedCoker31 x) =
      (t.onLiteralClosedCoker31 (a.rescaleClosedEntry31 x)).comp (a.entryIso Q.down).toLinearMap := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective v
  change a.entryIso T.down (s.onLiteralClosedCoker31 x ((LinearMap.range Q.down.d₁).mkQ z)) =
    t.onLiteralClosedCoker31 (a.rescaleClosedEntry31 x)
      (a.entryIso Q.down ((LinearMap.range Q.down.d₁).mkQ z))
  rw [s.onLiteralClosedCoker_mk31,a.rescaleEntryIso_mk31 T.down,a.rescaleEntryIso_mk31 Q.down,
    t.onLiteralClosedCoker_mk31]
  exact congrArg ((LinearMap.range (a.factor T.down).d₁).mkQ) (a.rescaleClosedEntry_even31 x z)

/-- The exact comparison square after projecting to the same original S. -/
theorem rescaleEntryCoker_projection31 (S : Singularity k R) (x : (LT₀).ZMap Q T 0) :
    S.model.dg.comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=s.entryCok T.down) (N:=t.entryCok (a.factor T.down)) (a.entryIso T.down).toLinearMap)
      (S.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 x)) =
    S.model.dg.comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=t.entryCok (a.factor Q.down)) (N:=t.entryCok (a.factor T.down))
        (t.onLiteralClosedCoker31 (a.rescaleClosedEntry31 x)))
      (S.coh.fromMap (M:=s.entryCok Q.down) (N:=t.entryCok (a.factor Q.down)) (a.entryIso Q.down).toLinearMap) :=
  (S.coh.mul (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (T:=t.entryCok (a.factor T.down))
    (s.onLiteralClosedCoker31 x) (a.entryIso T.down).toLinearMap).symm.trans
    ((congrArg (S.coh.fromMap (M:=s.entryCok Q.down) (N:=t.entryCok (a.factor T.down)))
      (a.rescaleEntryCoker_naturality31 x)).trans
        (S.coh.mul (M:=s.entryCok Q.down) (N:=t.entryCok (a.factor Q.down)) (T:=t.entryCok (a.factor T.down))
          (a.entryIso Q.down).toLinearMap (t.onLiteralClosedCoker31 (a.rescaleClosedEntry31 x))))

#print axioms rescaleClosedEntry31
#print axioms rescaleClosedEntry_even31
#print axioms rescaleEntryIso_mk31
#print axioms rescaleEntryCoker_naturality31
#print axioms rescaleEntryCoker_projection31
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
