import HigherReconstruction.HHBarCharHExtUnaryFrames
import HigherReconstruction.HHBarCharHExtUnaryCell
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false
variable [CharZero k]

def evenCell (k I : Type*) [Field k] [CharZero k] [Fintype I] [DecidableEq I] :
    Cell (evenWeights k I) I 2 where
  theta := letters k I
  first := HExt.first k I
  first_theta := section_value
  order := letters_order
  grade := section_grade
  pure := fun o d => pure_degree o d
  root := U k I
  nz := u_nonzero
  count := u_order
  weight := u_degree
  coeff x := aug x 1
  line := fun o d => pure_period o d

open Clifford

theorem q_nonzero : Q k I ≠ 0 := by
  intro h
  exact one_ne (congrArg Clifford.snd h)

theorem pure_base {x : Clifford k I} (o : x ∈ exactC k I 1) (d : x ∈ grade k I 1) :
    base (sectionOne (leading k I x)) = x := by
  apply Clifford.ext
  · exact pure_degree o.1 d.1
  · exact (pure_cross o.2 d.2).symm

theorem pure_root {x : Clifford k I} (o : x ∈ exactC k I 0) (d : x ∈ grade k I 1) :
    x = aug x.snd 0 • Q k I := by
  apply Clifford.ext
  · rw [fst_smul,Q,fst_pair,smul_zero]; exact pure_odd o.1 d.1
  · exact pure_constant o.2 d.2

def oddCell (k I : Type*) [Field k] [CharZero k] [Fintype I] [DecidableEq I] :
    Cell (oddWeights k I) I 1 where
  theta := liftL.comp (letters k I)
  first := leading k I
  first_theta := section_value
  order v := ⟨letters_order v,Submodule.zero_mem _⟩
  grade v := ⟨section_grade v,Submodule.zero_mem _⟩
  pure := fun o d => pure_base o d
  root := Q k I
  nz := q_nonzero
  count := ⟨Submodule.zero_mem _,in_exact []⟩
  weight := Q_grade
  coeff x := aug x.snd 0
  line := fun o d => pure_root o d

theorem scaled_square (r : k) :
    (r • Q k I) * (r • Q k I) = r^2 • base (U k I) := by
  have e : KoszulWick.sign (r • (1:Exterior k I)) = r • (1:Exterior k I) := by
    rw [← IsScalarTower.algebraMap_smul (Periodic k) r (1:Exterior k I),map_smul,map_one]
  apply Clifford.ext
  · simp only [fst_mul,fst_smul,snd_smul,Q,fst_pair,snd_pair,smul_zero,zero_mul,zero_add,
      e,fst_base]
    rw [smul_mul_assoc,one_mul,smul_smul,pow_two,U,
      ← IsScalarTower.algebraMap_smul (Periodic k) (r*r) (1:Exterior k I),
      ← IsScalarTower.algebraMap_smul (Periodic k) (r*r) (period k 1 • (1:Exterior k I)),smul_comm]
  · simp [snd_mul,Q]

#print axioms evenCell
#print axioms oddCell
#print axioms scaled_square
end Unary
end HExt
end HigherReconstruction.Characteristic.K
