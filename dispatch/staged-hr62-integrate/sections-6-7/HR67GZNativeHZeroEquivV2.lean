import HigherReconstruction.HR67GZLiteralChartInverse
import HigherReconstruction.GZJetPathIdeal

/-! On the exact source of the original marked arrow, pass from the
native weak-dual degree-zero cycles/boundaries to the already constructed
literal completed coefficient quotient. Both maps retain every coefficient. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q)
private abbrev nativeGZSourcePC := E.discreteModel.pc

def nativeGZZeroCycleRead : (whole (nativeGZSourcePC E)).Z 0 →ₗ[k] ZeroArray k q :=
  (degreeProjection 0).comp (chart.values.toLinearMap.comp ((whole (nativeGZSourcePC E)).Z 0).subtype)

theorem nativeGZZeroCycleRead_expand (z : (whole (nativeGZSourcePC E)).Z 0) :
    extendLinear 0 (nativeGZZeroCycleRead E z) = chart.values z.val :=
  extend_project 0 (chart_grade rfl 0 z.val z.property.1)

def nativeGZZeroCycle (x : ZeroArray k q) : (whole (nativeGZSourcePC E)).Z 0 := by
  let z := chart.values.symm (extendLinear 0 x)
  have hz : z ∈ (nativeGZSourcePC E).C 0 := nativeGZChart_symm_graded E 0 _ (extend_homogeneous 0 x)
  have hd : (nativeGZSourcePC E).d z = 0 := by
    change (nativeGZSourcePC E).d (chart.values.symm (extendLinear 0 x)) = 0
    rw [nativeGZChart_symm_d, degreeZero_closed, map_zero]
  exact ⟨z, hz, Submodule.mem_top, by simp [whole, hd]⟩

theorem nativeGZZeroCycle_read (x : ZeroArray k q) :
    nativeGZZeroCycleRead E (nativeGZZeroCycle E x) = x := by
  change degreeProjection 0 (chart.values (chart.values.symm (extendLinear 0 x))) = x
  rw [LinearEquiv.apply_symm_apply, project_extend]

def nativeGZZeroCycleEquiv : (whole (nativeGZSourcePC E)).Z 0 ≃ₗ[k] ZeroArray k q :=
  LinearEquiv.ofBijective (nativeGZZeroCycleRead E)
    ⟨fun x y h => Subtype.ext (chart.values.injective
      ((nativeGZZeroCycleRead_expand E x).symm.trans
        ((congrArg (extendLinear 0) h).trans (nativeGZZeroCycleRead_expand E y)))),
      fun x => ⟨nativeGZZeroCycle E x, nativeGZZeroCycle_read E x⟩⟩

theorem nativeGZZeroBoundary_image :
    ((whole (nativeGZSourcePC E)).Bd 0).map (nativeGZZeroCycleEquiv E).toLinearMap = boundariesZero E := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, _, hyz⟩ := hz
    have hy' : y ∈ (nativeGZSourcePC E).C (-1) := hy
    have eq : z.val = (nativeGZSourcePC E).d y := sub_eq_zero.mp ((Submodule.mem_bot).mp hyz)
    refine ⟨degreeProjection (-1) (chart.values y), ?_⟩
    change degreeProjection 0 (E.d (extendLinear (-1) (degreeProjection (-1) (chart.values y)))) =
      degreeProjection 0 (chart.values z.val)
    rw [extend_project (-1) (chart_grade rfl (-1) y hy'), ← E.d_coeff, eq]
  · rintro ⟨y, hy⟩
    let b := chart.values.symm (extendLinear (-1) y)
    have hb : b ∈ (nativeGZSourcePC E).C (-1) := nativeGZChart_symm_graded E (-1) _ (extend_homogeneous (-1) y)
    have hgrade : (nativeGZSourcePC E).d b ∈ (nativeGZSourcePC E).C 0 := (nativeGZSourcePC E).shift hb
    let z : (whole (nativeGZSourcePC E)).Z 0 := ⟨(nativeGZSourcePC E).d b, hgrade, Submodule.mem_top, by
      simp [whole, (nativeGZSourcePC E).sq b]⟩
    refine ⟨z, ⟨b, hb, Submodule.mem_top, by
      change (nativeGZSourcePC E).d b - (nativeGZSourcePC E).d b ∈ (⊥ : Submodule k _)
      simp⟩, ?_⟩
    change degreeProjection 0 (chart.values ((nativeGZSourcePC E).d b)) = x
    rw [E.d_coeff]
    change degreeProjection 0 (E.d (chart.values (chart.values.symm (extendLinear (-1) y)))) = x
    rw [LinearEquiv.apply_symm_apply]
    exact hy

private def nativeGZBoundaryQuotientEquiv : (whole (nativeGZSourcePC E)).H 0 ≃ₗ[k] HZero E :=
  Submodule.Quotient.equiv ((whole (nativeGZSourcePC E)).Bd 0) (boundariesZero E)
    (nativeGZZeroCycleEquiv E) (nativeGZZeroBoundary_image E)

def nativeGZHZeroEquiv : (whole (nativeGZSourcePC E)).H 0 ≃ₗ[k] (hZeroAlgebra E).T :=
  nativeGZBoundaryQuotientEquiv E

theorem nativeGZHZeroEquiv_class (z : (whole (nativeGZSourcePC E)).Z 0) :
    nativeGZHZeroEquiv E (Submodule.Quotient.mk z) =
      (boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val)) := rfl

#print axioms nativeGZZeroCycleEquiv
#print axioms nativeGZZeroBoundary_image
#print axioms nativeGZHZeroEquiv_class
end HigherReconstruction.PCDual.GZ.Literal
end
