import HigherReconstruction.DiagonalBRTVEntryCok
import HigherReconstruction.DiagonalBRTVSYStalkColimitIngress

/-! The fixed PV augmentation after the actual fold-cokernel change of
coordinates, and its exact class under the two arity-zero Theta maps.
This is a calculation on selected representatives, not a product on
arbitrary cohomology classes or an identification of dg quotients. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FoldPV
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open DiagonalClasses (H cycles cls)
open GenericLimit (ZeroLimit jZero dOut)
open GenericLimitHZero (cochainWindow)

universe u
variable {k R I : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
  (hb : Splits F b)

local notation "C₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "K₀" => Coh.residue R

/-- Transport the actual PV comparison along the even block of the
verified matrix fold. -/
def entryAug : (E₀).M →ₗ[R] (K₀).M :=
  (s.comparison h hb).comp (s.isoCok (point hb)).symm.toLinearMap

theorem entryAug_mk (x : (point hb).obj.part 0) :
    entryAug s h hb
      ((s.isoCok (point hb)) ((LinearMap.range (Fold.d₁ (point hb))).mkQ x)) =
    (show (K₀).M from
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (s.π ((aug x.val) 0))) := by
  change s.comparison h hb
    ((s.isoCok (point hb)).symm ((s.isoCok (point hb))
      ((LinearMap.range (Fold.d₁ (point hb))).mkQ x))) = _
  rw [LinearEquiv.symm_apply_apply] <;> exact s.comparison_mk h hb x

/-- The raw product of the literal arity-zero representatives,
with the entry augmentation composed on the left. -/
def foldedRaw : ZeroLimit k C₀ K₀ :=
  ColimitProduct.multiply k C₀ E₀ K₀
    (ColimitIngress.representative k (M:=E₀) (N:=K₀)
      (StalkComplex.morphism (entryAug s h hb)))
    (ColimitIngress.representative k (M:=C₀) (N:=E₀)
      (StalkComplex.morphism (s.isoCok (point hb)).toLinearMap))

def foldedCycle : cycles (cochainWindow k C₀ K₀) 0 :=
  ⟨foldedRaw s h hb, LinearMap.mem_ker.mpr (by
    change dOut k C₀ K₀ (foldedRaw s h hb) = 0
    unfold foldedRaw
    rw [ColimitIngress.representative_compose]
    exact ColimitIngress.representative_closed k _)⟩

private theorem foldedRaw_same :
    foldedRaw s h hb = jZero k C₀ K₀ 0
      (atZero k (M:=C₀) (N:=K₀) (s.comparison h hb)) := by
  unfold foldedRaw
  rw [ColimitIngress.representative_compose, ColimitIngress.representative,
    ColimitIngress.barRead_same]
  change jZero k C₀ K₀ 0
    (atZero k (M:=C₀) (N:=K₀)
      ((entryAug s h hb).comp (s.isoCok (point hb)).toLinearMap)) = _
  apply congrArg (jZero k C₀ K₀ 0)
  apply congrArg (atZero k (M:=C₀) (N:=K₀))
  apply LinearMap.ext
  intro x
  change s.comparison h hb ((s.isoCok (point hb)).symm ((s.isoCok (point hb)) x)) =
    s.comparison h hb x
  rw [LinearEquiv.symm_apply_apply]

theorem folded_theta_hzero :
    cls (cochainWindow k C₀ K₀) 0 (foldedCycle s h hb) =
      GenericLimitHZero.selectedAugmentation k s h hb := by
  rw [GenericLimitHZero.selectedAugmentation_actual]
  unfold GenericLimitHZero.classOf classAfterStageZero
  apply congrArg (cls (cochainWindow k C₀ K₀) 0)
  apply Subtype.ext
  change foldedRaw s h hb = _
  rw [cycleAfterStageZero_val]
  exact foldedRaw_same s h hb

#print axioms entryAug_mk
#print axioms folded_theta_hzero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FoldPV
end
