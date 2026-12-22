import HigherReconstruction.HHBarCharStrictCore
import HigherReconstruction.HHBarCharPresentation

/-!
The explicit homogeneous section of the residue subalgebra lands
in strict zero-ary cochains. Nothing about Hochschild comparison
is used to produce the lower bound on the characteristic image.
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

open AlgebraBar
variable [CharZero k] (ad : Adapted T b)

variable {u : End k I}

def centralLetter (hu : u ∈ central k T) (hw : wt (p+1) u) : L k T :=
  encode (k:=k) (T:=T) (n:=p+1) ⟨_,section_good hu hw⟩

omit [CharZero k] in
theorem decode_center (hu : u ∈ central k T) (hw : wt (p+1) u) :
    decode k T (centralLetter hu hw) = includeC k I u := read_encode _

theorem central_letter (hu : u ∈ central k T) (hw : wt (p+1) u) :
    (source ad).presentation.Central p (centralLetter hu hw) := by
  intro i
  apply injective
  change decode k T (product k T _ _) = decode k T (_ • product k T _ _)
  rw [decode_mul,map_smul,decode_mul,decode_center,g,sub_add_cancel]
  exact section_sign hu hw (decode_atom i 1)

def sectionCycle (hu : u ∈ central k T) (hw : wt (p+1) u) :
    (source ad).bar.cycles p :=
  ⟨put g p (centralLetter hu hw),(DG.strict_iff (source ad).presentation _ _).mpr
    ⟨by
      intro i hi
      have e : i.1 = p+1 := homogeneous _ hi
      rw [g,e,add_sub_cancel_right],by
      apply injective
      change decode k T (deriv ad (centralLetter hu hw)) = _
      rw [decode_d,decode_center,map_zero,includeC_closed ad hu],central_letter ad hu hw⟩⟩

theorem section_bracket {v : End k I} (hu : u ∈ central k T) (hw : wt (p+1) u)
    (hv : v ∈ central k T) (hg : wt (q+1) v) :
    (source ad).bar.bracket p q ((source ad).bar.cls p (sectionCycle ad hu hw))
      ((source ad).bar.cls q (sectionCycle ad hv hg)) = 0 :=
  (source ad).bar.strict_constants (v:=centralLetter hu hw) (w:=centralLetter hv hg) rfl rfl

#print axioms sectionCycle
#print axioms section_bracket
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
