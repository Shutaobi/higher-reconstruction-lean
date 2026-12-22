import HigherReconstruction.HHBarCharHExtClifford
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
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

namespace Laurent

def twice : ℤ →+ ℤ where
  toFun n := 2*n
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

def embed (k : Type*) [Field k] : Periodic k →+* Periodic k :=
  AddMonoidAlgebra.mapDomainRingHom k twice

theorem twice_inj : Function.Injective twice := by
  intro a b h
  change (2:ℤ)*a = 2*b at h
  omega

theorem embed_even (x : Periodic k) (n : ℤ) : embed k x (2*n) = x n :=
  Finsupp.mapDomain_apply twice_inj x n

theorem embed_odd (x : Periodic k) (n : ℤ) : embed k x (2*n+1) = 0 := by
  refine Finsupp.mapDomain_notin_range (f:=twice) x _ ?_
  rintro ⟨m,e⟩
  change 2*m=2*n+1 at e
  omega

theorem embed_period : embed k (period k 1) = period k 1 * period k 1 := by
  rw [periods]
  exact AddMonoidAlgebra.mapDomain_single (f:=twice)

def join (x y : Periodic k) : Periodic k := embed k x + period k 1 * embed k y

theorem even (x y : Periodic k) (n : ℤ) : join x y (2*n) = x n := by
  change embed k x (2*n) + (AddMonoidAlgebra.single (1:ℤ) (1:k) * embed k y) (2*n) = _
  rw [embed_even,AddMonoidAlgebra.single_mul_apply,show -(1:ℤ)+2*n=2*(n-1)+1 by omega,
    embed_odd,mul_zero,add_zero]

theorem odd (x y : Periodic k) (n : ℤ) : join x y (2*n+1) = y n := by
  change embed k x (2*n+1) + (AddMonoidAlgebra.single (1:ℤ) (1:k) * embed k y) (2*n+1) = _
  rw [embed_odd,AddMonoidAlgebra.single_mul_apply,show -(1:ℤ)+(2*n+1)=2*n by omega,
    embed_even,one_mul,zero_add]

theorem zero_iff (x y : Periodic k) : join x y = 0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    constructor <;> apply AddMonoidAlgebra.ext <;> intro n
    · rw [← even x y n,h];rfl
    · rw [← odd x y n,h];rfl
  · rintro ⟨rfl,rfl⟩;rw [join,map_zero,mul_zero,add_zero]

theorem onto (z : Periodic k) : ∃ x y, join x y = z := by
  let x : Periodic k := Finsupp.comapDomain twice z twice_inj.injOn
  let y : Periodic k := Finsupp.comapDomain (fun n => 2*n+1) z
    (show Function.Injective (fun n:ℤ => 2*n+1) from fun a b h => by change 2*a+1=2*b+1 at h;omega).injOn
  refine ⟨x,y,?_⟩
  apply AddMonoidAlgebra.ext
  intro n
  obtain ⟨j,e|e⟩ : ∃ j:ℤ,n=2*j ∨ n=2*j+1 := ⟨n/2,by omega⟩
  · rw [e,even];rfl
  · rw [e,odd];rfl

theorem domain (x : Periodic k) (h : IsNilpotent x) : x=0 :=
  isNilpotent_iff_eq_zero.mp h

#print axioms onto
#print axioms domain
#print axioms zero_iff
end Laurent
end HExt
end HigherReconstruction.Characteristic.K
