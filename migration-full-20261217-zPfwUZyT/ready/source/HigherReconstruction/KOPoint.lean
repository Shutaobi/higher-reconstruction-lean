import HigherReconstruction.KOHull
import HigherReconstruction.DiagonalTargetKernel
import Mathlib.LinearAlgebra.Isomorphisms

/-! Degreewise finiteness at the original Koszul point is not an extra
input: reducing the whole homogeneous coefficient matrix at zero detects
boundaries on cycles. This also works for a nonminimal source probe. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.FibreSize
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower
open DiagonalRight DiagonalCurved DiagonalRect DiagonalResidue DiagonalMixed
open DiagonalEnriched DiagonalClasses
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4800
variable {k : Type u} [Field k] {I : Type u} [Fintype I]
  {F : P k I} {b : I → P k I} (hb : Splits F b)
  (U : Probe (R k I) (curvature F)) (n : ℤ)

abbrev complex := DiagonalTensor.forget (algebraMap k (R k I)) (Maps U (point hb))
abbrev B := homBasis U.frame (point hb).frame

def reduce : cycles (complex hb U) n →ₗ[k] ((B hb U).idx n → k) where
  toFun x j := constantCoeff (((B hb U).basis n).equivFun x.val j)
  map_add' x y := by
    funext j
    change constantCoeff (((B hb U).basis n).equivFun (x.val + y.val) j) = _
    rw [map_add,Pi.add_apply,map_add]
    rfl
  map_smul' a x := by
    funext j
    change constantCoeff (((B hb U).basis n).equivFun
      (algebraMap k (R k I) a • (show (Maps U (point hb)).X n from x.val)) j) = a * constantCoeff (((B hb U).basis n).equivFun x.val j)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul]
    congr 1

theorem finite_of_detect {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] [FiniteDimensional k W]
    (p : V →ₗ[k] W) (U : Submodule k V) (h : LinearMap.ker p ≤ U) :
    FiniteDimensional k (V ⧸ U) := by
  haveI : FiniteDimensional k (V ⧸ LinearMap.ker p) :=
    Module.Finite.of_surjective p.quotKerEquivRange.symm.toLinearMap p.quotKerEquivRange.symm.surjective
  have d : LinearMap.ker p ≤ LinearMap.ker U.mkQ := by rwa [Submodule.ker_mkQ]
  apply Module.Finite.of_surjective ((LinearMap.ker p).liftQ U.mkQ d)
  intro y
  obtain ⟨x,rfl⟩ := U.mkQ_surjective y
  exact ⟨(LinearMap.ker p).mkQ x,rfl⟩

variable [DecidableEq I]

theorem detect : LinearMap.ker (reduce hb U n) ≤ exacts (complex hb U) n := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, n = j+1 := ⟨n-1,by omega⟩
  intro x h
  have hzero : x.val ∈ origin U (point hb) (j+1) := by
    apply (mem_cut ((B hb U).basis (j+1)) Finset.univ 0 x.val).mpr
    intro i
    exact (zero_box _).mpr (congrFun (show reduce hb U _ x = 0 from h) i)
  obtain ⟨z,hz,_⟩ := (creation hb U).kernel_exact (B hb U) (Finset.univ : Finset I).toList
    (Finset.nodup_toList _) j x.val x.property (origin_le hb U _ hzero)
  exact (boundary_at (D:=complex hb U) x.val).mpr ⟨z,hz⟩

theorem finite : FiniteDimensional k (H (complex hb U) n) :=
  finite_of_detect (reduce hb U n) _ (detect hb U n)

#print axioms finite_of_detect
#print axioms detect
#print axioms finite
end HigherReconstruction.PointRecovery.FibreSize
end
