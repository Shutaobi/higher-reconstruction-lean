import HigherReconstruction.DiagonalOrdinaryKernel
import HigherReconstruction.DiagonalCoordinateFrame

/-!
# Degreewise addresses for the two point tests

An address records the exterior index and the genuine Laurent exponent,
with the top-column shift on the opposite factor left visible.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalPoint DiagonalPowerBoxes
open DiagonalResidue
variable {b : I → P k I}
open DiagonalTensor

abbrev ordinaryK (b : I → P k I) := DiagonalTensor.forget
  (MvPowerSeries.C : k →+* P k I) (unrestrict b)

namespace Side

def row (t : Side) (j : Leg I) : Leg I :=
  match t with
  | first => floorIdx I
  | second => j

def col (t : Side) (j : Leg I) : Leg I :=
  match t with
  | first => j
  | second => ceilIdx I

def shift (t : Side) (j : Leg I) : ℤ := len I (t.row j) - len I (t.col j)

theorem shift_first (i : Leg I) : shift first i = -len I i := by
  rw [shift,row,col,floorIdx,len,vacuum_weight,zero_sub]

theorem shift_second (i : Leg I) : shift second i = len I i - Fintype.card I := by
  rw [shift,row,col,ceilIdx,len,summit_weight]

theorem sampled (t : Side) (x : ordinary k I) (j : Leg I) :
    sample t x j = origin k I (coeffs x (t.row j) (t.col j)) := by
  cases t <;> rfl

theorem sample_mono (t : Side) (n : ℤ) (x : (ordinaryK b).X n) (j : Leg I) :
    Mono (n+shift t j) (sample t x.val j) := by
  rw [sampled,shift,← add_sub_assoc,← small_entry]
  exact small_wt x.property _ _

structure Address (I : Type*) [Fintype I] (t : Side) (n : ℤ) where
  i : Leg I
  q : ℤ
  balance : 2*q = n + shift t i

variable {t : Side} {n : ℤ}

theorem Address.ext {r s : Address I t n} (h : r.i = s.i) : r = s := by
  rcases r with ⟨i,p,hp⟩
  rcases s with ⟨j,q,hq⟩
  change i = j at h
  subst j
  obtain rfl : p = q := by omega
  rfl

instance : Finite (Address I t n) := Finite.of_injective (fun x => x.i) (fun _ _ h => Address.ext h)

def record (b : I → P k I) (a : Address I t n) :
    (ordinaryK b).X n →ₗ[k] k where
  toFun x := sample t x.val a.i a.q
  map_add' x y := by
    rw [sampled,sampled,sampled]
    change origin k I (coeffs (x.val+y.val) _ _) a.q = _
    rw [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply,(origin k I).map_add]
    rfl
  map_smul' c x := by
    rw [sampled,sampled]
    change origin k I (coeffs ((MvPowerSeries.C c : P k I) • x.val) _ _) a.q = c * _
    rw [origin_coeff,origin_coeff,← IsScalarTower.algebraMap_smul (Target k I)
      (MvPowerSeries.C c : P k I),coeffs_smul]
    rw [← smul_eq_mul,IsScalarTower.algebraMap_smul]
    change constantCoeff ((MvPowerSeries.C c : P k I) * _) = _
    rw [map_mul,constantCoeff_C]

theorem record_zero (x : (ordinaryK b).X n) (h : ∀ a : Address I t n, record b a x = 0)
    (i : Leg I) : sample t x.val i = 0 := by
  apply Finsupp.ext
  intro q
  by_cases hq : 2*q = n + shift t i
  · exact h ⟨i,q,hq⟩
  · exact sample_mono t n x i q hq

#print axioms record
#print axioms record_zero
end Side
end
end HigherReconstruction.DiagonalOrdinary
