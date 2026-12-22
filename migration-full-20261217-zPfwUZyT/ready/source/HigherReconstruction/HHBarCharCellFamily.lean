import HigherReconstruction.HHBarCharCellShear
import HigherReconstruction.HHBarCharActualNil

/-!
Use the literal polynomial sections of B₀ for S=T, those of End(K)
for S=∅. Both cases use the same left-hand differential and shifts.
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

open Polys
namespace Family
variable [CharZero k] (M : Omission T b) (h : S ⊆ T)
  {u v : End k I} (f : _root_.Polynomial k)
set_option maxHeartbeats 650000


def base (M : Omission T b) (h : S ⊆ T) : HigherReconstruction.Characteristic.Envelope.Base (k → ordinary k I) where
  gr := polyGood k S
  mul := by
    intro n m x y hx hy
    exact ⟨poly_mul hx.1 hy.1,fun t => good_mul (hx.2 t) (hy.2 t)⟩
  one := ⟨Poly.const 1,fun _ => good_one S⟩
  d := (M.polyD false false).toAddMonoidHom
  degree := by
    intro n x hx
    exact M.polyD_good false false h hx
  sq := M.polyD_sq false false
  leibniz := by
    intro n x hx y
    funext t
    change M.polyD false false (x*y) t = (M.polyD false false x) t * y t +
      HigherReconstruction.Characteristic.Envelope.sign n (x * M.polyD false false y) t
    simp only [Omission.polyD_apply,Pi.mul_apply,Omission.df]
    rw [M.W.leibniz _ (parameter I (time false t)),parity_twist n (x t) (hx.2 t).1]
    unfold DiagonalWeights.twist HigherReconstruction.Characteristic.Envelope.sign
    split
    · rfl
    · rw [Point.negmul];rfl

theorem base_d (x : k → ordinary k I) (t : k) :
    (base M h).d x t = delta (D b) (x t) := by
  change M.df (time false t) (time false t) (x t) = _
  rw [Omission.formula,time_param]
  change _ + (0 : Target k I) • _ - (0 : Target k I) • _ = _
  rw [zero_smul,zero_smul,sub_zero,add_zero]

def sectionP (f : _root_.Polynomial k) (u : End k I) (t : k) : ordinary k I :=
  parameter I (f.eval t) • includeC k I u

omit [CharZero k] [DecidableEq I] in
theorem sectionP_apply (u : End k I) (t : k) :
    sectionP f u t = f.eval t • includeC k I u := rfl

omit [CharZero k] [DecidableEq I] in
theorem sectionP_one (u : End k I) (t : k) :
    sectionP 1 u t = includeC k I u := by
  rw [sectionP_apply,_root_.Polynomial.eval_one,one_smul]

theorem grade (hu : u ∈ central k T) (hw : wt n u) : sectionP f u ∈ (base M h).gr n := by
  refine ⟨(Poly.const (k:=k) (includeC k I u)).smul f,?_⟩
  intro t
  exact good_mono h (show sectionP f u t ∈ space k T n from
    (space k T n).smul_mem (f.eval t) (section_good hu hw))

theorem closed (hu : u ∈ central k T) : (base M h).d (sectionP f u) = 0 := by
  funext t
  rw [base_d,sectionP,map_smul,includeC_closed M.ad hu,smul_zero]
  rfl

omit [CharZero k] [DecidableEq I] in
theorem sectionP_add (u v : End k I) :
    sectionP f (u+v) = sectionP f u + sectionP f v := by
  funext t
  rw [sectionP,Pi.add_apply,sectionP,sectionP,map_add,smul_add]

omit [CharZero k] [DecidableEq I] in
theorem sectionP_product (u v : End k I) :
    sectionP f (u*v) = sectionP f u * sectionP 1 v := by
  funext t
  rw [Pi.mul_apply,sectionP_one,sectionP,sectionP,map_mul,smul_mul_assoc]

#print axioms base
#print axioms grade
#print axioms closed
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
