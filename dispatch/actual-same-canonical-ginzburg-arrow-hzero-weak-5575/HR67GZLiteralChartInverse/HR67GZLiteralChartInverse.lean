import HigherReconstruction.GZLiteralDifferential

/-! The inverse of the literal continuous-test chart preserves each
homogeneous piece, not just the forward coefficient read. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q)

theorem nativeGZChart_symm_graded (n : ℤ) (x : q.Path → k) (hx : homogeneous n x) :
    chart.values.symm x ∈ E.discreteModel.pc.C n := by
  let z := chart.values.symm x
  apply (E.discreteModel.pc_mem).mpr
  suffices h : z = z.comp (pick k I J q n) from LinearMap.congr_fun h
  apply Finsupp.lhom_ext
  intro p a
  have ha : Finsupp.single p a = a • test k I J q p := by simp [test, Finsupp.smul_single]
  change z (Finsupp.single p a) = z (pick k I J q n (Finsupp.single p a))
  rw [ha, map_smul, map_smul, pick_test]
  split
  · rw [map_smul]
  · have hread : z (test k I J q p) = x p :=
      (chart_test z p).symm.trans (congrFun (chart.values.apply_symm_apply x) p)
    rw [smul_zero, map_zero, hread, hx p ‹degree I J q p ≠ n›, smul_zero]

theorem nativeGZChart_symm_d (x : q.Path → k) :
    E.discreteModel.pc.d (chart.values.symm x) = chart.values.symm (E.d x) := by
  apply chart.values.injective
  rw [E.d_coeff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

#print axioms nativeGZChart_symm_graded
#print axioms nativeGZChart_symm_d
end HigherReconstruction.PCDual.GZ.Literal
end
