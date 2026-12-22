import HigherReconstruction.HHBarCharPolyMatrix
import HigherReconstruction.HHBarCharStrict
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
An honest homogeneous basis for the reduced algebra. No finite support
condition in the arity index is required. A letter is a finite sum
of homogeneous vectors, possibly in different Laurent weights.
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


abbrev IndexAt (k : Type*) [Field k] (T : Finset I) (n : ℤ) :=
  Module.Basis.ofVectorSpaceIndex k (space k T n)

abbrev Index (k : Type*) [Field k] (T : Finset I) := Σ n : ℤ, IndexAt k T n
abbrev L (k : Type*) [Field k] (T : Finset I) := Letters k (Index k T)
def g (j : Index k T) := j.1 - 1

abbrev basis (k : Type*) [Field k] (T : Finset I) (n : ℤ) :=
  Module.Basis.ofVectorSpace k (space k T n)

def value (j : Index k T) : ordinary k I := (basis k T j.1 j.2).val

def decode (k : Type*) [Field k] (T : Finset I) : L k T →ₗ[k] ordinary k I :=
  Finsupp.linearCombination k value

def encode (x : space k T n) : L k T :=
  Finsupp.lmapDomain k k (Sigma.mk n) ((basis k T n).repr x)

theorem homogeneous (x : space k T n) {j : Index k T} (hj : j ∈ (encode x).support) :
    j.1 = n := by
  classical
  rw [encode,Finsupp.lmapDomain_apply] at hj
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
  exact congrArg Sigma.fst e.symm

theorem decode_single (j : Index k T) (r : k) :
    decode k T (Finsupp.single j r) = r • value j := Finsupp.linearCombination_single _ _ _

theorem read_encode (x : space k T n) : decode k T (encode x) = x.val := by
  let f := (decode k T).comp ((Finsupp.lmapDomain k k (Sigma.mk n)).comp
    (basis k T n).repr.toLinearMap)
  have h : f = (space k T n).subtype := by
    apply (basis k T n).ext
    intro j
    change decode k T (Finsupp.lmapDomain k k (Sigma.mk n) ((basis k T n).repr
      (basis k T n j))) = (basis k T n j).val
    rw [Module.Basis.repr_self,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      decode_single,one_smul]
    rfl
  exact DFunLike.congr_fun h x

def select (n : ℤ) (v : L k T) : L k T := v.filter (fun a => a.1 = n)

theorem selected (n : ℤ) (v : L k T) : ∃ x : space k T n, encode x = select n v := by
  induction v using Finsupp.induction_linear with
  | zero =>
    refine ⟨0,?_⟩
    rw [encode,map_zero,map_zero,select,Finsupp.filter_zero]
  | add u v hu hv =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    exact ⟨x+y,by rw [show encode (x+y) = encode x + encode y by
                        rw [encode,map_add,map_add]; rfl,hx,hy]; exact Finsupp.filter_add.symm⟩
  | single j r =>
    rcases j with ⟨d,a⟩
    by_cases h : d = n
    · subst d
      refine ⟨r • basis k T n a,?_⟩
      rw [select,Finsupp.filter_single_of_pos _ (by rfl),encode,map_smul,Module.Basis.repr_self,
        Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    · refine ⟨0,?_⟩
      rw [select,Finsupp.filter_single_of_neg _ (by exact h),encode,map_zero,map_zero]

theorem select_self (v : L k T) (hv : ∀ a ∈ v.support, a.1 = n) : select n v = v := by
  apply Finsupp.ext
  intro a
  rw [select,Finsupp.filter_apply]
  split
  · rfl
  · rename_i e
    exact (Finsupp.notMem_support_iff.mp (fun ha => e (hv a ha))).symm

theorem decode_degree (v : L k T) (hv : ∀ a ∈ v.support, a.1 = n) :
    decode k T v ∈ good k T n := by
  obtain ⟨x,e⟩ := selected n v
  rw [select_self v hv] at e
  rw [← e,read_encode]
  exact x.property

#print axioms read_encode
#print axioms decode_degree
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
