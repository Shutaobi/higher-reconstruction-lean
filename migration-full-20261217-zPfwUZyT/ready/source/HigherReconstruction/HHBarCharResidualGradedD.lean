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
namespace Square
variable (b : I → P k I)

def d (n : ℤ) : Row b n →ₗ[k] Row b (n+1) where
  toFun x := ((ordinaryK b).d n x.1,⟨delta (D b) x.2.val,by
    have h := delta_wt b x.2.property
    rwa [show n-1+1=n+1-1 by omega] at h⟩)
  map_add' x z := Prod.ext (map_add ((ordinaryK b).d n) x.1 z.1)
    (Subtype.ext (map_add (delta (D b)) x.2.val z.2.val))
  map_smul' a x := Prod.ext (map_smul ((ordinaryK b).d n) a x.1)
    (Subtype.ext (map_smul (delta (D b)) (parameter I a) x.2.val))

theorem coeff_d (x : Row b n) : coeff b (n+1) (d b n x) = diff b (coeff b n x) := rfl

def complex : Cochain.{u,max u v} k where
  X := Row b
  d := d b
  dd _ x := Prod.ext (Subtype.ext (dsq b x.1.val)) (Subtype.ext (dsq b x.2.val))

def one : Row b 0 := (unitB b,0)

theorem coeff_one : coeff b 0 (one b) = (1,0) := rfl

theorem derivation (e : p+q=n) (x : Row b p) (y : Row b q) :
    d b n (m b e x y) =
      m b (show p+1+q=n+1 by omega) (d b p x) y +
      twist p (m b (show p+(q+1)=n+1 by omega) x (d b q y)) := by
  let t := show p+(q+1)=n+1 by omega
  have h : twist p (m b t x (d b q y)) = m b t (twist p x) (d b q y) :=
    (twist_map ((m b t).flip (d b q y)) p x).symm
  apply coeff_injective b _
  rw [h,coeff_d,coeff_m,map_add,coeff_m,coeff_m,coeff_d,coeff_d,invol_grade,leibniz]

/-- The explicit odd Laurent extension of End(K_h), independent of any
embedding into a larger factorization or choice of square root. -/
def algebra : DiagonalDGA.Algebra.{u,max u v} k where
  c := complex b
  u := one b
  m := m b
  du := by
    apply coeff_injective b _
    change coeff b (0+1) (d b 0 (one b)) = coeff b (0+1) 0
    rw [coeff_d,coeff_one,map_zero]
    apply Prod.ext
    · change delta (D b) 1 = 0
      rw [delta_apply,map_one,one_mul,mul_one,sub_self]
    · exact map_zero (delta (D b))
  unit {p} x := ⟨coeff_injective b p (unit (coeff b p x)).1,
                   coeff_injective b p (unit (coeff b p x)).2⟩
  assoc {p q r n t} e d x y z :=
    coeff_injective b t (associative (coeff b p x) (coeff b q y) (coeff b r z))
  leibniz {p q n} e x y := derivation b e x y

#print axioms derivation
#print axioms algebra
end Square


end Residual
end Axis
end HigherReconstruction.Characteristic.K
