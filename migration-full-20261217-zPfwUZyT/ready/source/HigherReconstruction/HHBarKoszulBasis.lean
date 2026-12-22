import HigherReconstruction.HHBarElevQuasi
import HigherReconstruction.HHBarCharHExtCompare
import Mathlib.LinearAlgebra.Basis.Prod
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! The actual parity Koszul model, in homogeneous representatives of
degrees zero and one. Multiplication by u^t identifies a representative
of degree j with degree j+2t. No finite-dimensionality of the power
series ring, endomorphisms, or the label set is required. -/

abbrev Cell (k I : Type*) [Field k] [Fintype I] (n : ℤ) :=
  (ordinaryK (0 : I → P k I)).X n
abbrev Pair (k I : Type*) [Field k] [Fintype I] := Cell k I 0 × Cell k I 1
abbrev Idx (k I : Type*) [Field k] [Fintype I] (n : ℤ) :=
  Module.Free.ChooseBasisIndex k (Cell k I n)
abbrev Label (k I : Type*) [Field k] [Fintype I] := Idx k I 0 ⊕ Idx k I 1

def coords (k I : Type*) [Field k] [Fintype I] : Pair k I ≃ₗ[k] Letters k (Label k I) :=
  ((Module.Free.chooseBasis k (Cell k I 0)).prod
    (Module.Free.chooseBasis k (Cell k I 1))).repr

/-- g is suspended. -/
def g : Label k I → ℤ
  | .inl _ => -1
  | .inr _ => 0

theorem period_add (p q : ℤ) : uPow k I p * uPow k I q = uPow k I (p+q) := by
  rw [uPow,uPow,AddMonoidAlgebra.single_mul_single,one_mul]; rfl

theorem period_zero : uPow k I 0 = 1 := rfl

theorem period_smul (p q : ℤ) (x : ordinary k I) :
    uPow k I p • uPow k I q • x = uPow k I (p+q) • x := by
  rw [← mul_smul, period_add]

theorem wt_period (p : ℤ) (hx : wt n x) : wt (2*p+n) (uPow k I p • x) :=
  degree.scalar (Mono.single _ _ rfl) hx

def compress (n : ℤ) (x : ordinary k I) (hx : wt n x) : Pair k I :=
  if he : n%2 = 0 then
    (⟨uPow k I (-(n/2)) • x,by
      have e := wt_period (-(n/2)) hx
      rwa [show 2* -(n/2)+n=0 by omega] at e⟩,0)
  else
    (0,⟨uPow k I (-(n/2)) • x,by
      have e := wt_period (-(n/2)) hx
      rwa [show 2* -(n/2)+n=1 by omega] at e⟩)

def write (n : ℤ) (x : ordinary k I) (hx : wt n x) : Letters k (Label k I) :=
  coords k I (compress n x hx)

def cellAt (n : ℤ) (z : Pair k I) : ordinary k I :=
  if n%2 = 0 then z.1.val else z.2.val

def read (k I : Type*) [Field k] [Fintype I] (n : ℤ) :
    Letters k (Label k I) →ₗ[k] ordinary k I where
  toFun z := uPow k I (n/2) • cellAt n ((coords k I).symm z)
  map_add' x y := by
    rw [map_add, ← smul_add]
    unfold cellAt
    split <;> rfl
  map_smul' a x := by
    rw [map_smul,RingHom.id_apply,Axis.coeff_smul, smul_comm (parameter I a) (uPow k I (n/2))]
    unfold cellAt
    split <;> rfl

theorem read_grade (n : ℤ) (z : Letters k (Label k I)) : wt n (read k I n z) := by
  change wt n (uPow k I (n/2) • cellAt n ((coords k I).symm z))
  generalize (coords k I).symm z = a
  unfold cellAt
  split
  · have e := wt_period (n/2) a.1.property
    rwa [show 2*(n/2)+0=n by omega] at e
  · have e := wt_period (n/2) a.2.property
    rwa [show 2*(n/2)+1=n by omega] at e

theorem read_write (hx : wt n x) : read k I n (write n x hx) = x := by
  change uPow k I (n/2) • cellAt n ((coords k I).symm (coords k I (compress n x hx))) = x
  rw [LinearEquiv.symm_apply_apply]
  by_cases e : n % 2 = 0 <;>
    simp [compress, cellAt, e, period_smul, period_zero]

#print axioms read_grade
#print axioms read_write
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
