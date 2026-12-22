import HigherReconstruction.HHBarCharBiTest
import HigherReconstruction.HHBarCharFrame
import HigherReconstruction.DiagonalBiactionCochain

/-!
For the reduced matrix subalgebra we now have actual closed cochains
into the original ordinary endomorphisms. Neither compatibility with the
two actions nor being closed is an external hypothesis on our cocycles.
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

def testApp (f : Test (source ad) n) {q t : ℤ} (e : n+q=t) :
    (DiagonalBar.bar (source ad)).X q →ₗ[k] (ordinaryK b).X t where
  toFun v := ⟨decode k T (f.raw v.val),(decode_degree _ (by
    intro i hi
    have h := f.grade v.property i hi
    unfold g at h
    omega)).1⟩
  map_add' v w := Subtype.ext (by
    change decode k T (f.raw (v.val+w.val)) = decode k T (f.raw v.val)+decode k T (f.raw w.val)
    rw [map_add,map_add])
  map_smul' r v := Subtype.ext (by
    change decode k T (f.raw (r • v.val)) = r • decode k T (f.raw v.val)
    rw [map_smul,map_smul])

def toTarget (f : Test (source ad) n) :
    Biaction.Coeval (frame ad).bi (incl ad) n where
  app := testApp ad f
  left {p q s t l} e d h x v := by
    rw [twist_as_sign (k:=k)]
    apply Subtype.ext
    change decode k T (f.raw (DiagonalBar.left (source ad) ((frame ad).encode p x) v.val)) =
      koszulSign k (n*p) • (x.val * decode k T (f.raw v.val))
    rw [(f.compat _ v.val v.property.1).1,theta_grade _ ((frame ad).grade x),sub_add_cancel]
    change decode k T (product k T _ _) = _
    rw [decode_mul,map_smul,frame_decode,coeff_smul,smul_mul_assoc,coeff_smul]
  right {p q s t l} e d h v x := by
    apply Subtype.ext
    change decode k T (f.raw (DiagonalBar.right (source ad)
      (θ g 1 ((frame ad).encode q x)) v.val)) =
      decode k T (f.raw v.val) * x.val
    rw [(f.compat _ v.val v.property.1).2]
    change decode k T (product k T _ _) = _
    rw [decode_mul,frame_decode]
  closed {p q} e v := by
    rw [twist_as_sign (k:=k)]
    apply Subtype.ext
    change delta (D b) (decode k T (f.raw v.val)) =
      koszulSign k n • decode k T (f.raw (bd (source ad) v.val))
    rw [← decode_d ad]
    change decode k T ((source ad).d (f.raw v.val)) = _
    rw [f.closed v.property.1,map_smul]

#print axioms testApp
#print axioms toTarget
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
