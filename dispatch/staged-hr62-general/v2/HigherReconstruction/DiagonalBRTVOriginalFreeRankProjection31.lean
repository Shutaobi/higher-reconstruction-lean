import HigherReconstruction.DiagonalBRTVOriginalFreeLineFactorThrough31

/-! Finite ordinary coordinate decompositions extend the proved free
rank-one case to finite free stalks and their actual retracts in the
same original singularity model. There is no assertion here about an
arbitrary bounded perfect complex or a new quotient comparison. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable (R : Type u) [CommRing R]

def freeRankCoh31 (n : ℕ) : Coh R where
  M := Fin n → R
  finite := Module.Finite.of_basis (Pi.basisFun R (Fin n))

def freeRankIn31 {n : ℕ} (i : Fin n) : R →ₗ[R] (Fin n → R) where
  toFun x j := if j = i then x else 0
  map_add' x y := by
    funext j
    change (if j = i then x + y else 0) =
      (if j = i then x else 0) + (if j = i then y else 0)
    by_cases h : j = i <;> simp [h]
  map_smul' a x := by
    funext j
    change (if j = i then a*x else 0) = a * (if j = i then x else 0)
    by_cases h : j = i <;> simp [h]

def freeRankOut31 {n : ℕ} (i : Fin n) : (Fin n → R) →ₗ[R] R where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem freeRank_sumComp31 (n : ℕ) :
    (∑ i : Fin n, (freeRankIn31 R i).comp (freeRankOut31 R i)) =
      (LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R)) := by
  apply LinearMap.ext
  intro x
  funext j
  rw [LinearMap.sum_apply, Finset.sum_apply]
  change (∑ i : Fin n, if j = i then x i else 0) = x j
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro i _ hi
    exact if_neg (Ne.symm hi)
  · intro hj
    exact False.elim (hj (Finset.mem_univ _))

variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
include nz

theorem Raw.freeRankProjection_ident_zero31 (n : ℕ) :
    U.singular.model.dg.ident (U.singular.coh.atModule (freeRankCoh31 R n)) = 0 := by
  let Q := freeRankCoh31 R n
  change U.singular.model.dg.ident (U.singular.coh.atModule Q) = 0
  have hsum : (∑ i : Fin n, (freeRankIn31 R i).comp (freeRankOut31 R i)) =
      (LinearMap.id : Q.M →ₗ[R] Q.M) := freeRank_sumComp31 R n
  rw [← U.singular.coh.one Q, ← hsum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact U.fromMap_factorThrough_freeLine_zero31 nz (M:=Q) (N:=Q)
    (freeRankOut31 R i) (freeRankIn31 R i)

theorem Raw.fromMap_factorThrough_freeRank_zero31 {M N : Coh R}
    (n : ℕ) (f : M.M →ₗ[R] (Fin n → R)) (g : (Fin n → R) →ₗ[R] N.M) :
    U.singular.coh.fromMap (M:=M) (N:=N) (g.comp f) = 0 := by
  let Q := freeRankCoh31 R n
  have hf : U.singular.coh.fromMap (M:=M) (N:=Q) f = 0 :=
    U.singular.model.dg.hzero_to_identZero31 (Raw.freeRankProjection_ident_zero31 R U nz n) _
  rw [U.singular.coh.mul (M:=M) (N:=Q) (T:=N) f g, hf]
  exact U.singular.model.dg.comp_zero_rightH031 _

theorem Raw.retractOfFreeRankProjection_ident_zero31 {M : Coh R}
    (n : ℕ) (f : M.M →ₗ[R] (Fin n → R)) (g : (Fin n → R) →ₗ[R] M.M)
    (h : g.comp f = LinearMap.id) : U.singular.model.dg.ident (U.singular.coh.atModule M) = 0 := by
  rw [← U.singular.coh.one M, ← h]
  exact Raw.fromMap_factorThrough_freeRank_zero31 R U nz n f g

#print axioms freeRank_sumComp31
#print axioms Raw.freeRankProjection_ident_zero31
#print axioms Raw.fromMap_factorThrough_freeRank_zero31
#print axioms Raw.retractOfFreeRankProjection_ident_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
