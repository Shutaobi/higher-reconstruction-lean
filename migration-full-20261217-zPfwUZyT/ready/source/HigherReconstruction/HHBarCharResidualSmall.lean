import HigherReconstruction.HHBarCharResidualCoefficients
import HigherReconstruction.HHBarCharResidualMap
import HigherReconstruction.DiagonalExteriorTransport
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
namespace Small
abbrev Rest (S : Finset I) := {i : I // i ∉ S}

variable {R : Type*} [CommRing R]
def restrictV (R : Type*) [CommRing R] (S : Finset I) :
    (I → R) →ₗ[R] (Rest S → R) where
  toFun v i := v i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendV (R : Type*) [CommRing R] (S : Finset I) :
    (Rest S → R) →ₗ[R] (I → R) where
  toFun v i := if hi : i ∉ S then v ⟨i,hi⟩ else 0
  map_add' x y := by
    funext i
    rw [Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext i
    rw [Pi.smul_apply]
    split <;> simp

abbrev compressE (R : Type*) [CommRing R] (S : Finset I) : Λ R I →ₐ[R] Λ R (Rest S) := ExteriorAlgebra.map (restrictV R S)
abbrev expandE (R : Type*) [CommRing R] (S : Finset I) : Λ R (Rest S) →ₐ[R] Λ R I := ExteriorAlgebra.map (extendV R S)

theorem restrict_extend (v : Rest S → R) : restrictV R S (extendV R S v) = v :=
  funext fun i => dif_pos i.2

theorem extend_restrict (v : I → R) (i : I) :
    extendV R S (restrictV R S v) i = if i ∈ S then 0 else v i := by
  change (if hi : i ∉ S then v i else 0) = _
  split_ifs <;> rfl

theorem pull_push (z : Λ R (Rest S)) : compressE R S (expandE R S z) = z := by
  have e : (restrictV R S).comp (extendV R S) = LinearMap.id := LinearMap.ext restrict_extend
  rw [compressE,expandE,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,e,ExteriorAlgebra.map_id,AlgHom.id_apply]

theorem pull_zero (hi : i ∈ S) :
    restrictV R S (Pi.single i (1:R)) = 0 := by
  funext j
  exact Pi.single_eq_of_ne (fun e : j.1=i => j.2 (e.symm ▸ hi)) _

theorem pull_wedge (hi : i ∈ S) (z : Λ R I) :
    compressE R S (wedge (R:=R) (Pi.single i 1) z) = 0 := by
  rw [wedge_apply,compressE,map_mul,ExteriorAlgebra.map_apply_ι,pull_zero hi,map_zero,zero_mul]

theorem contract_map {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
    (L : U →ₗ[R] V) (a : Module.Dual R V) (z : Ext R U) :
    contract a (ExteriorAlgebra.map L z) = ExteriorAlgebra.map L (contract (a.comp L) z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes,CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x v hx =>
    change contract a (ExteriorAlgebra.map L (ExteriorAlgebra.ι R v * x)) =
      ExteriorAlgebra.map L (contract (a.comp L) (ExteriorAlgebra.ι R v * x))
    simp only [map_mul,ExteriorAlgebra.map_apply_ι,CliffordAlgebra.contractLeft_ι_mul,hx,
      LinearMap.comp_apply,map_sub,map_smul]

theorem push_on (z : Λ R (Rest S)) (hi : i ∈ S) :
    contract (LinearMap.proj i : (I → R) →ₗ[R] R) (expandE R S z) = 0 := by
  have e : (LinearMap.proj i : (I → R) →ₗ[R] R).comp (extendV R S) = 0 := by
    apply LinearMap.ext
    intro v
    exact dif_neg (not_not.mpr hi)
  rw [expandE,contract_map,e,contract,map_zero,LinearMap.zero_apply,map_zero]

theorem restrict_grade (n : ℤ) (z : Λ (Periodic R) I) (h : z ∈ extVec R I n) :
    compressE (Periodic R) S z ∈ extVec R (Rest S) n :=
  pi_to_pi _ (fun _ hx i => hx i.1) _ _ h

theorem extend_grade (n : ℤ) (z : Λ (Periodic R) (Rest S)) (h : z ∈ extVec R (Rest S) n) :
    expandE (Periodic R) S z ∈ extVec R I n := by
  refine pi_to_pi (extendV (Periodic R) S) ?_ _ _ h
  intro x hx i
  change Mono 0 (if hi : i ∉ S then x ⟨i,hi⟩ else 0)
  split
  · exact hx _
  · exact Mono.zero _

#print axioms pull_push
#print axioms push_on
#print axioms extend_grade
end Small


end Residual
end Axis
end HigherReconstruction.Characteristic.K
