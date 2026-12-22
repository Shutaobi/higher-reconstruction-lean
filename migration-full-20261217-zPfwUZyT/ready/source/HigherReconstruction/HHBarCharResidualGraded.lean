import HigherReconstruction.HHBarCharResidualFlat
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
namespace Square
variable (b : I → P k I)
abbrev Row (b : I → P k I) (n : ℤ) := (ordinaryK b).X n × (ordinaryK b).X (n-1)

def coeff (n : ℤ) : Row b n →ₗ[k] Flat k I where
  toFun x := (x.1.val,x.2.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_injective (n : ℤ) : Function.Injective (coeff b n) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem invol_grade (x : Row b n) : coeff b n (twist n x) = invol (coeff b n x) := by
  rw [twist_map]
  apply Prod.ext
  · change (twist n (x.1.val,x.2.val)).1 = parity x.1.val
    rw [parity_twist n _ x.1.property]
    unfold twist
    split <;> rfl
  · change (twist n (x.1.val,x.2.val)).2 = -parity x.2.val
    rw [parity_twist (n-1) _ x.2.property,← twist_succ,sub_add_cancel]
    unfold twist
    split <;> rfl

def combine (e : p+q=n) (x : Row b p) (y : Row b q) : Row b n :=
  (⟨(product (coeff b p x) (coeff b q y)).1,by
    refine degree.add ?_ ?_
    · exact e ▸ degree.mul x.1.property y.1.property
    · have t := degree.scalar
        (Mono.single (1 : P k I) (1:ℤ) (show (2:ℤ)*1=2 by rfl))
        (degree.mul x.2.property (parity_wt _ _ y.2.property))
      rw [show 2+(p-1+(q-1))=n by omega] at t
      exact t⟩,
   ⟨(product (coeff b p x) (coeff b q y)).2,by
    refine degree.add ?_ ?_
    · have t := degree.mul x.1.property y.2.property
      rw [show p+(q-1)=n-1 by omega] at t
      exact t
    · have t := degree.mul x.2.property (parity_wt _ _ y.1.property)
      rw [show p-1+q=n-1 by omega] at t
      exact t⟩)

def m (e : p+q=n) : Row b p →ₗ[k] Row b q →ₗ[k] Row b n where
  toFun x := {
    toFun := combine b e x
    map_add' u v := (coeff_injective b n) (right_add (coeff b p x) (coeff b q u) (coeff b q v))
    map_smul' a u := (coeff_injective b n) (right_smul a (coeff b p x) (coeff b q u)) }
  map_add' u v := LinearMap.ext fun x =>
    (coeff_injective b n) (left_add (coeff b p u) (coeff b p v) (coeff b q x))
  map_smul' a u := LinearMap.ext fun x =>
    (coeff_injective b n) (left_smul a (coeff b p u) (coeff b q x))

theorem coeff_m (e : p+q=n) (x : Row b p) (y : Row b q) :
    coeff b n (m b e x y) = product (coeff b p x) (coeff b q y) := rfl

#print axioms coeff_m
#print axioms invol_grade
end Square


end Residual
end Axis
end HigherReconstruction.Characteristic.K
