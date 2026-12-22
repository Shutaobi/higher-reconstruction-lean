import HigherReconstruction.HHBarCharHExtPolarField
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

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
variable [Fintype J] {y w : J → I} {o : Option I} {T : Finset I} {i : I}

variable {r : Rest (axes y w o) → P k (Rest (axes y w o))}
    {h : P k (Rest (axes y w o))}

theorem erase_slice {S : Finset I} (j : Rest S) (h : P k (Rest S)) :
    FormalCoordinateErasure.erase {j.val} (inlineP k S h) =
    inlineP k S (FormalCoordinateErasure.erase {j} h) := by
  rw [FormalCoordinateErasure.erase,FormalCoordinateErasure.erase,inlineP,substAlgHom_apply,
    substAlgHom_apply,rescale_eq_subst,rescale_eq_subst,
    subst_comp_subst_apply (safeIn k S) (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) (safeIn k S)]
  congr 1
  funext t
  rw [variablesIn,subst_X (HasSubst.smul_X _)]
  change FormalCoordinateErasure.mask (R:=k) {j.val} t.val • (X t.val : P k I) =
    MvPowerSeries.subst (variablesIn k S)
      (FormalCoordinateErasure.mask (R:=k) {j} t • (X t : P k (Rest S)))
  rw [subst_smul (safeIn k S),subst_X (safeIn k S),variablesIn]
  have eq : t.val = j.val ↔ t=j := Subtype.ext_iff.symm
  simp only [FormalCoordinateErasure.mask,Finset.mem_singleton,eq]

theorem erase_quad (k : Type*) [Field k] (t : some i ≠ o) :
    FormalCoordinateErasure.erase {i} (quadratic k o) = quadratic k o := by
  cases o with
  | none => rw [quadratic,map_zero]
  | some j =>
    have ne : j ≠ i := fun e => t (congrArg some e.symm)
    simp [quadratic,ne]

theorem erase_splitF (j : Rest (axes y w o)) (h : P k (Rest (axes y w o))) :
    FormalCoordinateErasure.erase {j.val} (splitF y w o h) =
    splitF y w o (FormalCoordinateErasure.erase {j} h) := by
  have d : j.val ∉ axes y w o := j.property
  have e : some j.val ≠ o := fun h => d (sq_ax h)
  rw [splitF,map_add,map_add,map_sum,erase_quad k e,erase_slice,splitF]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro t _
  have ey : y t ≠ j.val := fun h => d (h ▸ left_ax (o:=o) (w:=w) t)
  have ew : w t ≠ j.val := fun h => d (h ▸ right_ax (o:=o) (y:=y) t)
  simp [ey,ew]

theorem erase_order {F : P k I} {n : ℕ} (T : Finset I)
    (d : F ∈ IsLocalRing.maximalIdeal (P k I)^n) :
    FormalCoordinateErasure.erase T F ∈ IsLocalRing.maximalIdeal (P k I)^n :=
  map_order _ (fun i => by rw [erase_X]; split <;> simp) d

#print axioms erase_splitF
#print axioms erase_order
end Polar
end HExt
end HigherReconstruction.Characteristic.K
