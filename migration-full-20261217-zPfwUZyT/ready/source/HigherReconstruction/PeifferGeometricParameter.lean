import HigherReconstruction.PeifferConstructParameter
import HigherReconstruction.PeifferSeriesEvaluation
import HigherReconstruction.CompletedBarFiniteAdic

/-! # From the geometric central parameter to the actual reduced algebra

No prior O-algebra structure on A, reduced quotient, finite-free chart,
or residue-pairing datum is required. The local base T is separate from A.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries IsLocalRing
universe u
variable {k A T : Type u} [Field k] [Ring A] [Algebra k A]
  [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T] {t : T} (ht : t ∈ maximalIdeal T)


def fibre (k A : Type u) [Field k] [Ring A] [Algebra k A]
    {T : Type u} [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
    (t : T) : Submodule k A :=
  (LinearMap.range (LinearMap.lsmul T A t)).restrictScalars k

def parameterAlgebra (k A : Type u) [Field k] [Ring A] [Algebra k T] [Algebra T A]
    (ht : t ∈ maximalIdeal T) : Algebra (O k) A :=
  ((algebraMap T A).comp (evaluate (k:=k) ht).toRingHom).toAlgebra'
    (fun p x => Algebra.commutes (evaluate ht p) x)

theorem compatible (ht : t ∈ maximalIdeal T) :
    let _ := parameterAlgebra k A ht
    IsScalarTower k (O k) A := by
  letI := parameterAlgebra k A ht
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change algebraMap k A c = algebraMap T A (evaluate ht (algebraMap k (O k) c))
  rw [(evaluate ht).commutes,IsScalarTower.algebraMap_apply k T A]

omit [Algebra k A] [IsScalarTower k T A] in
theorem scalar_X (x : A) :
    let _ := parameterAlgebra k A ht
    (X : O k) • x = t • x := by
  letI := parameterAlgebra k A ht
  change (X:O k) • x = t • x
  rw [Algebra.smul_def (X:O k),Algebra.smul_def t]
  change algebraMap T A (evaluate ht (X:O k)) * x = _
  rw [evaluate_X]

theorem fibre_eq (ht : t ∈ maximalIdeal T) :
    let _ := parameterAlgebra k A ht
    let _ := compatible (k:=k) (A:=A) ht
    atX k A = fibre k A t := by
  letI := parameterAlgebra k A ht
  letI := compatible (k:=k) (A:=A) ht
  ext x
  change (∃ y : A, (X : O k) • y = x) ↔ ∃ y : A, t • y = x
  simp only [scalar_X (k:=k) ht]

structure Pack (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  R : Type u
  [ring : Ring R]
  [fieldAlg : Algebra k R]
  [paramAlg : Algebra (O k) R]
  [tower : IsScalarTower k (O k) R]
  chart : Parameter k A R

attribute [instance] Pack.ring Pack.fieldAlg Pack.paramAlg Pack.tower

def construct (ht : t ∈ maximalIdeal T) [IsNoetherianRing T] [Module.Finite T A]
    [Module.Finite k (A ⧸ fibre k A t)] : Pack k A := by
  letI := parameterAlgebra k A ht
  letI := compatible (k:=k) (A:=A) ht
  letI : Module.Finite k (A ⧸ atX k A) := by
    rw [fibre_eq ht]
    infer_instance
  letI := CompletedBarFiniteAdic.finite_complete_maximal (R:=T) A
  exact {
    R := Red k A
    chart := build (separated_of_base (maximalIdeal T) t ht (scalar_X (k:=k) (A:=A) ht)) }

variable [IsNoetherianRing T] [Module.Finite T A]
  [Module.Finite k (A ⧸ fibre k A t)]

theorem construct_scalar (p : O k) :
    (construct (k:=k) (A:=A) ht).chart.g p = algebraMap T A (evaluate ht p) := rfl

theorem construct_X :
    (construct (k:=k) (A:=A) ht).chart.g X = algebraMap T A t := by
  rw [construct_scalar,evaluate_X]

theorem construct_kernel (x : A) :
    (construct (k:=k) (A:=A) ht).chart.q x = 0 ↔ ∃ n : ℕ, t^n • x = 0 := by
  letI := parameterAlgebra k A ht
  have pow (n : ℕ) : (X : O k)^n • x = t^n • x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,one_smul]
    | succ n ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,ih,scalar_X (k:=k) ht]
  exact (qzero (k:=k) x).trans (by simp only [pow])

#print axioms construct
#print axioms construct_X
#print axioms construct_kernel
end HigherReconstruction.ResidueDual.Series

