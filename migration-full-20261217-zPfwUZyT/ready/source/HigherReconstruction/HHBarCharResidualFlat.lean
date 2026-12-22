import HigherReconstruction.HHBarCharResidualModels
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

abbrev Flat (k I : Type*) [Field k] := ordinary k I × ordinary k I
def product (f g : Flat k I) : Flat k I :=
  (f.1 * g.1 + uPow k I 1 • (f.2 * parity g.2), f.1 * g.2 + f.2 * parity g.1)

def diff (b : I → P k I) (f : Flat k I) : Flat k I :=
  (delta (D b) f.1, delta (D b) f.2)
def invol (f : Flat k I) : Flat k I := (parity f.1, -parity f.2)

theorem associative (f g h : Flat k I) :
    product (product f g) h = product f (product g h) := by
  apply Prod.ext <;>
    simp only [product,map_add,map_mul,map_smul,parity_twice,add_mul,mul_add,smul_add,
      smul_mul_assoc,mul_smul_comm,mul_assoc] <;> abel

theorem unit (f : Flat k I) :
    product (1,0) f = f ∧ product f (1,0) = f := by
  constructor <;> apply Prod.ext <;> simp [product]

theorem grade_flip (b : I → P k I) (z : ordinary k I) :
    delta (D b) (parity z) = -parity (delta (D b) z) := by
  rw [delta_apply,delta_apply,map_sub,map_mul,map_mul,parity_twice,D_odd,Point.negmul,Point.mulneg]
  abel

theorem leibniz (b : I → P k I) (f g : Flat k I) :
    diff b (product f g) = product (diff b f) g + product (invol f) (diff b g) := by
  apply Prod.ext <;>
    simp only [diff,product,invol,Prod.fst_add,Prod.snd_add,map_add,map_smul,delta_mul,
      grade_flip,Point.negmul,Point.mulneg,smul_add,smul_neg] <;> abel

theorem left_add (f g h : Flat k I) : product (f+g) h = product f h + product g h := by
  apply Prod.ext <;> simp only [product,Prod.fst_add,Prod.snd_add,add_mul,smul_add] <;> abel

theorem right_add (f g h : Flat k I) : product f (g+h) = product f g + product f h := by
  apply Prod.ext <;> simp only [product,Prod.fst_add,Prod.snd_add,mul_add,map_add,smul_add] <;> abel

theorem left_smul (a : k) (f g : Flat k I) : product (a • f) g = a • product f g := by
  apply Prod.ext <;> simp only [product,Prod.smul_fst,Prod.smul_snd,coeff_smul,
    smul_mul_assoc,smul_add,smul_comm (uPow k I 1) (parameter I a)]

theorem right_smul (a : k) (f g : Flat k I) : product f (a • g) = a • product f g := by
  apply Prod.ext <;> simp only [product,Prod.smul_fst,Prod.smul_snd,coeff_smul,map_smul,
    mul_smul_comm,smul_add,smul_comm (uPow k I 1) (parameter I a)]

#print axioms associative
#print axioms leibniz
#print axioms right_smul
end Square


end Residual
end Axis
end HigherReconstruction.Characteristic.K
