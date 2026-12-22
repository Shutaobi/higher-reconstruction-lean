import HigherReconstruction.HR67GZPCChartInverseContinuous
import HigherReconstruction.GZLiteralContinuity

/-! Exact conditional comparison from the native completed paths to the
same supplied PC model equipped with its actual PathChart and actual
differential read. The chart is not constructed or assumed available.
No quasi-isomorphism is postulated for this change of coordinates. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Unbounded
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {e : I}
variable {S : Ordinary.PC k} (C : PathChart q e S.data)

theorem suppliedPCChart_inverse_graded (n : ℤ) (x : q.Path → k)
    (hx : homogeneous n x) : C.values.symm x ∈ S.space.data.pc.C n := by
  have h : C.values.symm x = (C.values.symm x).comp (S.space.data.proj n) := by
    apply C.basis.ext
    intro p
    change C.values.symm x (C.basis p) =
      C.values.symm x (S.space.data.proj n (C.basis p))
    have hp : C.basis p ∈ S.space.data.C (degree I J q p) := C.basis_grade p
    by_cases he : degree I J q p = n
    · rw [he] at hp
      rw [S.space.data.proj_same hp]
    · rw [S.space.data.proj_ne hp he, map_zero, C.value]
      simpa only [LinearEquiv.apply_symm_apply] using hx p he
  exact (S.space.data.pc_mem).mpr (fun z => LinearMap.congr_fun h z)

variable {E : CoefficientDifferential (k:=k) q}

def suppliedPCChartChain
    (hD : ∀ z : Dual k S.space.V,
      C.values (S.space.data.pc.d z) = E.d (C.values z)) :
    Chain (Raw.forget (E.differential.pc e)).space.pc (Raw.forget S).space.pc where
  f := C.values.symm.toLinearMap.comp chart.values.toLinearMap
  graded := by
    intro n x hx
    change C.values.symm (chart.values x) ∈ S.space.data.pc.C n
    have hx' : x ∈ E.discreteModel.pc.C n := hx
    exact suppliedPCChart_inverse_graded C n _ (chart_grade rfl n x hx')
  comm := by
    intro x
    apply C.values.injective
    change C.values (C.values.symm (chart.values (E.discreteModel.pc.d x))) =
      C.values (S.space.data.pc.d (C.values.symm (chart.values x)))
    rw [LinearEquiv.apply_symm_apply,E.d_coeff,
      hD (C.values.symm (chart.values x)),LinearEquiv.apply_symm_apply]

variable (hD : ∀ z : Dual k S.space.V,
  C.values (S.space.data.pc.d z) = E.d (C.values z))

theorem suppliedPCChartChain_continuous :
    @Continuous _ _ (weak k (Test k I J q)) (weak k S.space.V)
      (suppliedPCChartChain C hD).f := by
  letI : TopologicalSpace (Dual k (Test k I J q)) := weak k (Test k I J q)
  letI : TopologicalSpace (q.Path → k) := productTopology (k:=k) (q:=q)
  letI : TopologicalSpace (Dual k S.space.V) := weak k S.space.V
  exact C.toChart.values_symm_continuous_of_finite_reads.comp chart_continuous

theorem suppliedPCChartChain_mul (x y : Dual k (Test k I J q)) :
    (suppliedPCChartChain C hD).f ((E.differential.algebra e).pointed.mul x y) =
      S.data.pointed.mul ((suppliedPCChartChain C hD).f x) ((suppliedPCChartChain C hD).f y) := by
  apply C.values.injective
  change C.values (C.values.symm (chart.values ((E.differential.algebra e).pointed.mul x y))) =
    C.values (S.data.pointed.mul (C.values.symm (chart.values x)) (C.values.symm (chart.values y)))
  rw [LinearEquiv.apply_symm_apply,AlgebraData.mul_eq,AlgebraData.mul_eq]
  change chart.values (convolution x y) =
    C.values (S.data.μ.f (pairing (C.values.symm (chart.values x)) (C.values.symm (chart.values y))))
  calc
    chart.values (convolution x y) = prod (chart.values x) (chart.values y) := E.coeff_mul x y
    _ = prod (C.values (C.values.symm (chart.values x)))
        (C.values (C.values.symm (chart.values y))) := by simp only [LinearEquiv.apply_symm_apply]
    _ = _ := (funext (C.product _ _)).symm

theorem suppliedPCChartChain_vertex :
    (suppliedPCChartChain C hD).f (vertex (k:=k) (q:=q) e) = S.data.e := by
  apply C.values.injective
  change C.values (C.values.symm (chart.values (vertex (k:=k) (q:=q) e))) = C.values S.data.e
  rw [LinearEquiv.apply_symm_apply]
  funext p
  rw [C.vertex]
  simp only [vertex,LinearEquiv.apply_symm_apply]

theorem suppliedPCChartChain_inverse_apply (y : Dual k S.space.V) :
    (suppliedPCChartChain C hD).f (chart.values.symm (C.values y)) = y := by
  change C.values.symm (chart.values (chart.values.symm (C.values y))) = y
  simp only [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]

theorem suppliedPCChartChain_inverse_mem (n : ℤ) (y : Dual k S.space.V)
    (hy : y ∈ S.space.data.pc.C n) :
    chart.values.symm (C.values y) ∈ (Raw.forget (E.differential.pc e)).space.pc.C n :=
  suppliedPCChart_inverse_graded (E.differential.pathChart e) n _ (C.degree n y hy)

theorem suppliedPCChartChain_quasi : QuasiIso (suppliedPCChartChain C hD) := by
  apply ConeExact.quasiIso
  intro n a b _ hb _ hdb
  let F := suppliedPCChartChain C hD
  let x : Dual k (Test k I J q) := chart.values.symm (C.values b)
  have hx : x ∈ (Raw.forget (E.differential.pc e)).space.pc.C n :=
    suppliedPCChartChain_inverse_mem C (E:=E) n b hb
  have hF : F.f x = b := suppliedPCChartChain_inverse_apply C hD b
  have hi : Function.Injective F.f :=
    C.values.symm.injective.comp chart.values.injective
  refine ⟨x,0,hx,(S.space.data.pc.C _).zero_mem,hi ?_,?_⟩
  · rw [F.comm,hF,← hdb]
  · rw [hF,map_zero,add_zero]

theorem suppliedPCChartChain_unit :
    (suppliedPCChartChain C hD).f (E.differential.pc e).unit.one = S.unit.one := by
  let F := suppliedPCChartChain C hD
  let y : Dual k (Test k I J q) := chart.values.symm (C.values S.unit.one)
  have hy : F.f y = S.unit.one := suppliedPCChartChain_inverse_apply C hD S.unit.one
  have h := suppliedPCChartChain_mul C hD (E.differential.pc e).unit.one y
  change F.f ((E.differential.pc e).data.pointed.mul (E.differential.pc e).unit.one y) =
    S.data.pointed.mul (F.f (E.differential.pc e).unit.one) (F.f y) at h
  rw [(E.differential.pc e).unit.left y,hy] at h
  exact (h.trans (S.unit.right _)).symm

def suppliedPCChartRaw :
    (Raw.forget S).data.Hom (Raw.forget (E.differential.pc e)).data where
  f := suppliedPCChartChain C hD
  cont := suppliedPCChartChain_continuous C hD
  vertex := suppliedPCChartChain_vertex C hD
  one := suppliedPCChartChain_unit C hD
  mult := suppliedPCChartChain_mul C hD
  quasi := suppliedPCChartChain_quasi C hD

#print axioms suppliedPCChart_inverse_graded
#print axioms suppliedPCChartChain_mul
#print axioms suppliedPCChartChain_quasi
#print axioms suppliedPCChartRaw
end HigherReconstruction.PCDual.GZ.Literal
end
