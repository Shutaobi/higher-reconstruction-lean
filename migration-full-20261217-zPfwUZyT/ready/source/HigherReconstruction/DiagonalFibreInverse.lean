import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.LaurentEvaluateOne
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

theorem generalized {V : Type*} [AddCommGroup V] [Module k V] (d : V →ₗ[k] V) :
    ∃ h : V →ₗ[k] V, (d.comp h).comp d = d := by
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨h,hh⟩ := g.exists_extend
  refine ⟨h,LinearMap.ext fun x => ?_⟩
  have a : h (d x) = g (d.rangeRestrict x) :=
    DFunLike.congr_fun hh (d.rangeRestrict x)
  have b : d (g (d.rangeRestrict x)) = d x :=
    congrArg Subtype.val (DFunLike.congr_fun hg (d.rangeRestrict x))
  simp only [LinearMap.comp_apply,a,b]

theorem matrix_inverse (D : Matrix B B k) : ∃ H : Matrix B B k, D * H * D = D := by
  classical
  obtain ⟨h,hh⟩ := generalized (Matrix.toLin' D)
  refine ⟨LinearMap.toMatrix' h,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',hh]

#print axioms generalized
#print axioms matrix_inverse
end HigherReconstruction.PointRecovery.Fibre
end
