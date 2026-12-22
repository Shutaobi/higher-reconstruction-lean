import HigherReconstruction.HHBarCharHExtClifford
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

namespace Clifford

def base : Exterior k I →+* Clifford k I where
  toFun x := pair x 0
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := ext rfl (zero_add _).symm
  map_mul' _ _ := by apply ext <;> simp [fst_mul,snd_mul]

@[simp] theorem fst_base (x : Exterior k I) : (base x).fst = x := rfl
@[simp] theorem snd_base (x : Exterior k I) : (base x).snd = 0 := rfl

def Q (k I : Type*) [Field k] : Clifford k I := pair 0 1
def Qi (k I : Type*) [Field k] : Clifford k I := pair 0 (period k (-1) • 1)

theorem square : Q k I * Q k I = base (period k 1 • (1 : Exterior k I)) := by
  apply ext <;> simp [Q,fst_mul,snd_mul]

theorem undo : Q k I * Qi k I = 1 ∧ Qi k I * Q k I = 1 := by
  have h : period k 1 * period k (-1) = 1 := by rw [periods];rfl
  constructor <;> apply ext <;> simp [Q,Qi,fst_mul,snd_mul,map_smul,smul_smul,h]

theorem unit : IsUnit (Q k I) := ⟨⟨Q k I,Qi k I,undo.1,undo.2⟩,rfl⟩

theorem twist_base (x : Exterior k I) :
    Q k I * base x = base (KoszulWick.sign x) * Q k I := by
  apply ext <;> simp [Q,fst_mul,snd_mul]

theorem anticommute (i : I) :
    Q k I * base (theta k i) = -(base (theta k i) * Q k I) := by
  rw [twist_base,theta,CliffordAlgebra.involute_ι,map_neg,neg_mul]

theorem expand (x : Clifford k I) : x = base x.fst + base x.snd * Q k I := by
  apply ext <;> simp [Q,fst_mul,snd_mul]

def weight (n : ℤ) (x : Clifford k I) : Prop :=
  x.fst ∈ piece k I n ∧ x.snd ∈ piece k I (n-1)

theorem Q_grade : weight 1 (Q k I) := by
  exact ⟨Submodule.zero_mem _,by rw [sub_self];exact piece_one⟩

theorem Qi_grade : weight (-1) (Qi k I) := by
  refine ⟨Submodule.zero_mem _,?_⟩
  change (period k (-1)) • (1 : Exterior k I) ∈ piece k I (-1-1)
  rw [Algebra.smul_def,mul_one]
  exact piece_laurent (Mono.single _ _ (by decide))

#print axioms square
#print axioms unit
#print axioms anticommute
#print axioms Qi_grade
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
