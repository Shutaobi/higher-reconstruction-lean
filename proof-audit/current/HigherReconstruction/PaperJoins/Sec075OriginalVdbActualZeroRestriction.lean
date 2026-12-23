import HigherReconstruction.PaperJoins.Sec075OriginalMarkedArrow

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal.OriginalMarkedRead
open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedQuotient
  HigherReconstruction.CompletedGinzburg HigherReconstruction.PCTensor
  HigherReconstruction.PCDual.Ordinary HigherReconstruction.PCDual.Unbounded
  HigherReconstruction.PCDual.Joint
open HigherReconstruction.CompletedPathProduct (wordDegree degree_append sumCuts sumCuts_congr sumCuts_zero)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

private theorem zeroExtendCont75 :
    @Continuous _ _ (pointTopology (fun (a : DegreeZero q → k) p => a p))
      (productTopology (k:=k) (q:=q)) zeroExtend := by
  apply continuous_point (fun (g : q.Path → k) p => g p)
  intro p
  letI := pointTopology (fun (a : DegreeZero q → k) z => a z)
  letI : TopologicalSpace k := ⊥
  change Continuous (fun a : DegreeZero q → k => zeroExtend a p)
  by_cases h : wordDegree q p.arrows = 0
  · have e : (fun a : DegreeZero q → k => zeroExtend a p) = fun a => a ⟨p,h⟩ := by
      funext a; simp [zeroExtend,h]
    rw [e]
    exact point_continuous (fun (a : DegreeZero q → k) z => a z) ⟨p,h⟩
  · have e : (fun a : DegreeZero q → k => zeroExtend a p) = fun _ => (0:k) := by
      funext a; simp [zeroExtend,h]
    rw [e]
    exact continuous_const

private theorem fullZeroOff75 (x : DegreeZero q → k) (v : I) (s : List J)
    (hs : wordDegree q s ≠ 0) : full q (zeroExtend x) v s = 0 := by
  unfold full
  split
  · exact dif_neg hs
  · rfl

private theorem zeroExtendProd75 (x y : DegreeZero q → k) :
    zeroExtend (prodZero x y) = prod (zeroExtend x) (zeroExtend y) := by
  apply oldZero
  intro p hp
  have h : wordDegree q p.arrows ≠ 0 := fun he => hp (by simp [degree,he])
  change sumCuts (fun l r => full q (zeroExtend x) p.start l *
    full q (zeroExtend y) (finish q p.start l) r) p.arrows = 0
  refine (sumCuts_congr (g:=fun _ _ => (0:k)) p.arrows ?_).trans (sumCuts_zero _)
  intro l r hlr
  have hd : wordDegree q l + wordDegree q r = wordDegree q p.arrows :=
    (degree_append q l r).symm.trans (congrArg (wordDegree q) hlr)
  by_cases hl : wordDegree q l = 0
  · have hr : wordDegree q r ≠ 0 := by omega
    simp only [fullZeroOff75 y (finish q p.start l) r hr, mul_zero]
  · simp only [fullZeroOff75 x p.start l hl, zero_mul]

variable {R Λ : Type u} [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ]
  [IsScalarTower k R Λ] [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

/-- Reconstruct the original all-vertex arrow, rather than postulating it or
postulating agreement on an entire completed degree-zero layer. -/
theorem restrictOriginalVdB75 [Fintype I]
    (X : HAdjoin.Data k Λ) (e : I) (E : CoefficientDifferential (k:=k) (gamma q))
    (v : I → Λ) (free : v e = X.e) (total : (∑ i, v i) = 1)
    (U : CoefficientArrow E e (Canonical.start R X))
    (marks : ∀ i, U.f (chart.values (vertex i)) = (Canonical.presentation R X).E (v i))
    (uqi : QuasiIso U.chain) :
    ∃ F : OriginalArrow R E v,
      (∀ y : DegreeZero (gamma q) → k,
        (Canonical.presentation R X).E (F.f y) = U.f (zeroExtend y)) ∧
      QuasiIso ((F.zero X e free total).extend (start_single R X)).chain := by
  let C := Canonical.presentation R X
  let g : (DegreeZero (gamma q) → k) →ₗ[k] Λ :=
    C.E.symm.toLinearMap.comp (U.f.comp (zeroExtend (q:=gamma q) (k:=k)))
  have read (y : DegreeZero (gamma q) → k) : C.E (g y) = U.f (zeroExtend y) :=
    C.E.apply_symm_apply _
  let F : OriginalArrow R E v := {
    f := g
    cont := by
      letI := pointTopology (fun (a : DegreeZero (gamma q) → k) p => a p)
      letI := productTopology (q:=gamma q) (k:=k)
      letI := weak k (Canonical.start R X).space.V
      letI := (adicBasis (IsLocalRing.maximalIdeal R) Λ).topology
      exact C.inv.comp (U.cont.comp zeroExtendCont75)
    boundary := by
      intro x hx
      have h0 : homogeneous 0 (E.d x) := by simpa using E.grade (-1) x hx
      apply C.E.injective
      calc
        C.E (g (restrictZero (E.d x))) = U.f (zeroExtend (restrictZero (E.d x))) := read _
        _ = U.f (E.d x) := congrArg U.f (oldZero h0)
        _ = (Canonical.start R X).space.data.pc.d (U.f x) := U.comm x
        _ = C.E 0 := ((start_single R X).d_zero _).trans (map_zero C.E).symm
    marked := by
      intro i
      have hg : homogeneous 0 (chart.values (vertex (k:=k) (q:=gamma q) i)) :=
        chart_grade (D:=E.differential.tests) rfl 0 _ (E.differential.vertex_graded i)
      exact C.E.injective ((read _).trans ((congrArg U.f (oldZero hg)).trans (marks i)))
    mult := by
      intro x y
      apply C.E.injective
      calc
        C.E (g (prodZero x y)) = U.f (zeroExtend (prodZero x y)) := read _
        _ = U.f (prod (zeroExtend x) (zeroExtend y)) := congrArg U.f (zeroExtendProd75 x y)
        _ = (Canonical.start R X).data.μ.f (pairing (U.f (zeroExtend x)) (U.f (zeroExtend y))) :=
          U.mult _ _
        _ = (Canonical.start R X).data.pointed.mul (C.E (g x)) (C.E (g y)) := by
          rw [AlgebraData.mul_eq, read x, read y]
        _ = C.E (g x * g y) := (C.mul _ _).symm }
  exact ⟨F, read, original_quasi X e E F free total U read
    (fun n hn x hx => (start_single R X).other hn (U.grade n x hx)) uqi⟩

#print axioms restrictOriginalVdB75
end HigherReconstruction.PCDual.GZ.Literal.OriginalMarkedRead
end
