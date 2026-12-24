import HigherReconstruction.HHBarCharHExtRead
import HigherReconstruction.DiagonalPointRead
import HigherReconstruction.HHBarCharHyperComparison
import HigherReconstruction.HHBarCharHExtPath

/-! Degreewise finite dimensionality of the ACTUAL full raw tensor K end,
including nonisolated potentials and omitted coordinates. Every matrix
position of weight zero has at most one Laurent exponent. No finite
coefficient hypothesis on the full periodic algebra is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved
open DiagonalWeights DiagonalExterior ExteriorFiniteBasis FormalDiagonalHessian
open CompletedDiagonalOperators CompletedDiagonalSpecialization DiagonalMixed
open DiagonalScalar DiagonalOrdinary DiagonalDGA DiagonalClasses DiagonalEnriched
open MvPowerSeries DiagonalPowerBoxes Axis.Hyper
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
  {T : Finset I} {b : I → P k I}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600

local notation "Wgt" => DiagonalWeights.piece (exteriorPiBasis (Periodic k) I) (weight (Fintype.card I)) (0:ℤ)
local notation "Slots" => DiagonalWeights.Slot (weight (Fintype.card I)) (0:ℤ)

/-- Closed-point reading of the original ordinary cohomology in the
actual fixed homogeneous matrix piece. -/
def originalFullKReadAtWeightZero31 (hc : Clean T b) :
    H (ordinaryK b) 0 →ₗ[k] Wgt where
  toFun z := ⟨PointRecovery.Corner.readK hc z, by
    obtain ⟨z,rfl⟩ := (exacts (ordinaryK b) 0).mkQ_surjective z
    exact DiagonalOrdinary.small_wt z.val.property⟩
  map_add' x y := Subtype.ext (map_add (PointRecovery.Corner.readK hc) x y)
  map_smul' a x := by
    obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) 0).mkQ_surjective x
    rw [← map_smul]
    apply Subtype.ext
    change small k I (a • x.val.val) = _
    exact (small_k a x.val.val).trans (IsScalarTower.algebraMap_smul (Periodic k) a (small k I x.val.val))

theorem originalFullKReadAtWeightZeroInjective31 (hc : Clean T b) :
    Function.Injective (originalFullKReadAtWeightZero31 hc) := by
  intro x y h
  exact PointRecovery.Corner.readK_inj hc (congrArg Subtype.val h)

theorem originalFullKFiniteHZeroOfClean31 (hc : Clean T b) :
    FiniteDimensional k (H (ordinaryK b) 0) := by
  classical
  let f := (DiagonalWeights.extract (exteriorPiBasis (Periodic k) I)
    (weight (Fintype.card I)) (0:ℤ)).comp (originalFullKReadAtWeightZero31 hc)
  exact FiniteDimensional.of_injective f
    ((DiagonalWeights.extract_injective _ _ _).comp (originalFullKReadAtWeightZeroInjective31 hc))

/-- Pass from the very same raw homogeneous columns of K to its actual
dg End, without exchanging the labels or using a finite-dimensionality
assumption on the full algebra of Laurent operators. -/
theorem actualOriginalFullPointFiniteHZero31 {F : P k I}
    (hb : Splits F b) (hc : Clean T b) :
    FiniteDimensional k (H0 (Endk (algebraMap k (R k I)) (PointRecovery.point hb))) := by
  letI : FiniteDimensional k (H (ordinaryAlgebra b).c 0) :=
    originalFullKFiniteHZeroOfClean31 hc
  let e := Intrinsic.HEquiv.ofArrow (Differential.ordinaryIso hb).arrow
    (Differential.ordinaryIso hb).quasi
  exact FiniteDimensional.of_injective (e.e 0).symm.toLinearMap (e.e 0).symm.injective

#print axioms originalFullKFiniteHZeroOfClean31
#print axioms actualOriginalFullPointFiniteHZero31
end HigherReconstruction.Characteristic.K.HExt
end
