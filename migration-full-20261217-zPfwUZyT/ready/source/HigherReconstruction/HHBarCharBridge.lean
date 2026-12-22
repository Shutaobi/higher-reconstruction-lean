import HigherReconstruction.HHBarCharMatrixCoeval
import HigherReconstruction.HHBarCharMatrixIso
import HigherReconstruction.DiagonalBiactionTarget
import HigherReconstruction.DiagonalEnvelopeQuasi
import HigherReconstruction.DiagonalRestrictedCharacteristic
import HigherReconstruction.DiagonalTransportTower

/-!
The actual bar resolution over the smaller enveloping algebra and
comparison with an arbitrary K-injective replacement over the original.
The map need not be onto for the characteristic upper bound.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar


open DiagonalBar (Test Grade θ theta_grade bd twist_as_sign)
variable [CharZero k] (ad : Adapted T b)

open DiagonalEnriched
open DiagonalBar (baseTest markedTest coeval_on_unit)
variable (hb : Splits F b)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev restrictedAug :=
  (toTarget ad (baseTest (source ad))).asNatural hb (incl_inj ad)

theorem restrictedAug_apply (x : (DiagonalBar.bar (source ad)).X p) :
    ((restrictedAug ad hb).atObj ()).app p x =
      ((incl ad).f.comp (frame ad).beta).app p x := by
  apply Subtype.ext
  change decode k T (DiagonalBar.aug (source ad) x.val) = ((frame ad).beta.app p x).val
  rw [← (frame ad).beta_val,frame_decode]

theorem restrictedAug_quasi : (restrictedAug ad hb).QuasiIso := by
  have h := (incl_quasi ad).comp (beta_quasi ad)
  intro X
  cases X
  constructor
  · intro n y hy
    obtain ⟨x,hx,w,hw⟩ := h.lift n y hy
    refine ⟨x,hx,w,?_⟩
    rw [restrictedAug_apply]
    exact hw
  · intro n x hx hw
    obtain ⟨w,hw⟩ := hw
    rw [restrictedAug_apply] at hw
    exact h.detect n x hx ⟨w,hw⟩

def testUnit : cycles (DiagonalBar.bar (source ad)) 0 :=
  ⟨(frame ad).sectionAt (algebra ad).u,(frame ad).section_closed _ (algebra ad).du⟩

theorem testUnit_apply : ((restrictedAug ad hb).atObj ()).app 0 (testUnit ad).val = unitB b := by
  rw [restrictedAug_apply]
  change (incl ad).f.app 0 ((frame ad).beta.app 0 ((frame ad).sectionAt (algebra ad).u)) = _
  rw [(frame ad).beta_section]
  rfl

variable (W : Resolution (diagonalModule hb))

theorem bar_class (z : (source ad).bar.cycles p) :
    ∃ y : HH hb W (p+1), characteristic hb W (p+1) y =
      pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) := by
  let α := envelopeInclusion (incl ad) (incl_inj ad)
  have hα : Quasi α.f := envelopeInclusion_quasi (incl ad) (incl_inj ad) (incl_quasi ad)
  let v := (toTarget ad (markedTest z)).asCycle hb (incl_inj ad)
  obtain ⟨u,hu⟩ := characteristic_of_restricted_resolution hb W α hα
    (restrictedAug ad hb) (restrictedAug_quasi ad hb) v (testUnit ad) (testUnit_apply ad hb)
  refine ⟨u,hu.trans ?_⟩
  rw [pointIso_cls]
  apply congrArg (cls (ordinaryK b) (p+1))
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (decode k T) (coeval_on_unit z (frame ad).unit)

theorem bar_image (z : (source ad).bar.HH p) :
    ∃ y : HH hb W (p+1), characteristic hb W (p+1) y =
      pointIso ad p ((source ad).bar.chi p z) := by
  obtain ⟨z,rfl⟩ := (source ad).bar.cls_surjective p z
  exact bar_class ad hb W z

#print axioms restrictedAug_quasi
#print axioms bar_class
#print axioms bar_image
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
