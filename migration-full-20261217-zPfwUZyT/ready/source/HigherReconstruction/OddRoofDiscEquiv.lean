import HigherReconstruction.OddRoofDiscVariables
/-! The exact change on the formal disc is invertible via the inverse
linear map. Proved with the actual substitution-composition law. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap HigherReconstruction.Characteristic.Unfold
set_option maxHeartbeats 800000

namespace DiscChart
variable {k I J : Type*} [Field k]

open MvPowerSeries

def entries [DecidableEq I] (u : (I → k) ≃ₗ[k] (J → k)) (i : I) (j : J) : k :=
  u (Pi.single i 1) j

theorem basis_sum [Fintype I] [DecidableEq I] (v : I → k) :
    (∑ i, v i • (Pi.single i 1 : I → k)) = v := by
  funext a
  rw [Finset.sum_apply,Finset.sum_eq_single a]
  · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro i _ hi; rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
  · simp

theorem dual_cancel [Fintype J] [DecidableEq I] [DecidableEq J]
    (u : (I → k) ≃ₗ[k] (J → k)) (i l : I) :
    (∑ j, entries u.symm j i * entries u l j) = (Pi.single l 1 : I → k) i := by
  have e := congrArg u.symm (basis_sum (u (Pi.single l 1)))
  rw [map_sum,LinearEquiv.symm_apply_apply] at e
  rw [← e,Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (u : (I → k) ≃ₗ[k] (J → k))

theorem pull_cancel_X (i : I) :
    pull (entries u) (linVars (entries u.symm) i) = X i := by
  rw [linVars,map_sum]
  simp only [map_smul,pull_X,linVars,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,dual_cancel]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · intro j _ hj; rw [Pi.single_eq_of_ne (Ne.symm hj),zero_smul]
  · simp

theorem pull_cancel : (pull (entries u)).comp (pull (entries u.symm)) = AlgHom.id k _ := by
  apply AlgHom.ext
  intro f
  rw [AlgHom.comp_apply,pull,pull,substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (allowed (entries u.symm)) (allowed (entries u))]
  have e : (fun s => subst (linVars (entries u)) (linVars (entries u.symm) s)) = X := by
    funext s
    simpa only [pull,substAlgHom_apply] using pull_cancel_X u s
  rw [e,← map_algebraMap_eq_subst_X]
  change MvPowerSeries.map (RingHom.id k) f = f
  rw [MvPowerSeries.map_id]
  rfl

def changeVars : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k :=
  AlgEquiv.ofAlgHom (pull (entries u)) (pull (entries u.symm)) (pull_cancel u) (pull_cancel u.symm)

theorem changeVars_symm : (changeVars u).symm = changeVars u.symm := by
  apply AlgEquiv.ext
  intro f
  rfl

theorem changeVars_X (j : J) :
    changeVars u (X j) = ∑ i, u (Pi.single i 1) j • (X i : MvPowerSeries I k) :=
  pull_X (entries u) j

#print axioms dual_cancel
#print axioms pull_cancel_X
#print axioms pull_cancel
#print axioms changeVars_symm
#print axioms changeVars_X
end DiscChart
end HigherReconstruction.OddRoof
