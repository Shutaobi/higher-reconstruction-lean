import HigherReconstruction.HHBarCharResidualEven
import HigherReconstruction.HHBarCharResidualGraded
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

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}
namespace Small
variable (S : Finset I) (f : Rest S → P k (Rest S))

theorem twist_val (x : (ordinaryK f).X n) : (twist n x).val = parity x.val := by
  rw [parity_twist _ _ x.property]
  unfold twist
  split <;> rfl

theorem into_real (e : p+q=n) (x : Square.Row f p) (z : Square.Row f q) :
    (intoBody S f n (Square.m f e x z).1).val =
      (intoBody S f p x.1).val * (intoBody S f q z.1).val +
        uPow k I 1 • ((intoBody S f (p-1) x.2).val * parity (intoBody S f (q-1) z.2).val) := by
  let a : (ordinaryK f).X n := (ordinaryAlgebra f).m e x.1 z.1
  let t : (ordinaryK f).X (p-1+(q-1)) := (ordinaryAlgebra f).m rfl x.2 (twist (q-1) z.2)
  have hu : 2*(1:ℤ)+(p-1+(q-1))=n := by omega
  let v : (ordinaryK f).X n := ⟨uPow k (Rest S) 1 • t.val,
    hu ▸ degree.scalar (Mono.single _ _ rfl) t.property⟩
  have h : (Square.m f e x z).1 = a + v := by
    apply Subtype.ext
    change x.1.val*z.1.val + uPow k (Rest S) 1 • (x.2.val*parity z.2.val) =
      x.1.val*z.1.val + uPow k (Rest S) 1 • (x.2.val*(twist (q-1) z.2).val)
    rw [twist_val S f z.2]
  rw [h,map_add,Submodule.coe_add,into_period S f 1 hu t v rfl]
  dsimp only [a,t]
  rw [into_mul,into_mul,into_parity]

theorem into_imag (e : p+q=n) (x : Square.Row f p) (z : Square.Row f q) :
    (intoBody S f (n-1) (Square.m f e x z).2).val =
      (intoBody S f p x.1).val * (intoBody S f (q-1) z.2).val +
        (intoBody S f (p-1) x.2).val * parity (intoBody S f q z.1).val := by
  have h : (Square.m f e x z).2 =
      (ordinaryAlgebra f).m (show p+(q-1)=n-1 by omega) x.1 z.2 +
      (ordinaryAlgebra f).m (show p-1+q=n-1 by omega) x.2 (twist q z.1) := by
    apply Subtype.ext
    change x.1.val*z.2.val + x.2.val*parity z.1.val =
      x.1.val*z.2.val + x.2.val*(twist q z.1).val
    rw [twist_val S f z.1]
  rw [h,map_add,Submodule.coe_add,into_mul,into_mul,into_parity]

variable [CharZero k] (b : I → P k I)
theorem into_d_at (e : p+1=n)
    (x : (ordinaryK (residualB S b)).X p) (z : (ordinaryK (residualB S b)).X n)
    (hz : z.val = delta (D (residualB S b)) x.val) :
    (intoBody S (residualB S b) n z).val =
      delta (baseD S (adapt S b)) (intoBody S (residualB S b) p x).val := by
  subst n
  have h : z = (ordinaryK (residualB S b)).d p x := Subtype.ext hz
  rw [h,into_d]

#print axioms into_real
#print axioms into_imag
#print axioms into_d_at
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
