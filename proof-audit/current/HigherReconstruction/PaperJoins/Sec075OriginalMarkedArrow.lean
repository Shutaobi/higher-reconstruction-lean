import HigherReconstruction.GZLiteralOriginalTheorem

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal.OriginalMarkedRead
open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedQuotient
  HigherReconstruction.CompletedGinzburg HigherReconstruction.CompletedPathProduct
  HigherReconstruction.PCTensor HigherReconstruction.Moser
open HigherReconstruction.PCDual.Ordinary HigherReconstruction.PCDual.Unbounded
  HigherReconstruction.PCDual.Joint
open scoped Classical

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

/-- The whole homogeneous degree-zero chart, not just finite path sums. -/
theorem oldZero {x : q.Path → k} (hx : homogeneous 0 x) :
    zeroExtend (restrictZero x) = x := by
  classical
  funext p
  by_cases hp : wordDegree q p.arrows = 0
  · simp [zeroExtend, restrictZero, hp]
  · have h : x p = 0 := hx p (by unfold degree; omega)
    simp [zeroExtend, hp, h]

variable [Fintype I] [Fintype J] {R Λ : Type u} [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

omit [Fintype J] in
/-- The only comparison with the independently supplied, pre-deletion
marked VdB arrow is its actual value on degree-zero coefficients.
The source is the original full quiver, not its one-vertex deletion. -/
theorem original_homogeneous
    (X : HAdjoin.Data k Λ) (e : I) (E : CoefficientDifferential (k:=k) (gamma q))
    {v : I → Λ} (F : OriginalArrow R E v)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (U : CoefficientArrow E e (Canonical.start R X))
    (atZero : ∀ y : DegreeZero (gamma q) → k,
      (Canonical.presentation R X).E (F.f y) = U.f (zeroExtend y))
    (gradedIntoZero : ∀ (n : ℤ), n ≠ 0 → ∀ (y : (gamma q).Path → k),
      homogeneous n y → U.f y = 0)
    (n : ℤ) (x : (gamma q).Path → k) (hx : homogeneous n x) :
    ((F.zero X e free total).extend (start_single R X)).f x = U.f x := by
  change (Canonical.presentation R X).E (F.f (restrictZero x)) = U.f x
  by_cases hn : n = 0
  · subst n
    rw [atZero, oldZero hx]
  · simp only [ext_zero hx hn, map_zero, gradedIntoZero n hn x hx]

omit [Fintype J] in
/-- Transport only the weak equivalence of the supplied pre-deletion
arrow. Equality on original homogeneous *cycles* induces equality on each
quotient group; no equality of mixed-degree infinite sums is used. -/
theorem original_quasi
    (X : HAdjoin.Data k Λ) (e : I) (E : CoefficientDifferential (k:=k) (gamma q))
    {v : I → Λ} (F : OriginalArrow R E v)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (U : CoefficientArrow E e (Canonical.start R X))
    (atZero : ∀ y : DegreeZero (gamma q) → k,
      (Canonical.presentation R X).E (F.f y) = U.f (zeroExtend y))
    (gradedIntoZero : ∀ (n : ℤ), n ≠ 0 → ∀ (y : (gamma q).Path → k),
      homogeneous n y → U.f y = 0)
    (weakU : QuasiIso U.chain) :
    QuasiIso ((F.zero X e free total).extend (start_single R X)).chain := by
  let V := (F.zero X e free total).extend (start_single R X)
  change QuasiIso V.chain
  intro n
  have eqH : (wholeMap V.chain).onH n = (wholeMap U.chain).onH n := by
    apply LinearMap.ext
    intro c
    induction c using Submodule.Quotient.induction_on with
    | _ z =>
      have hg : z.val ∈ E.discreteModel.pc.C n := z.property.1
      have eqZ : (wholeMap V.chain).cycles n z = (wholeMap U.chain).cycles n z := by
        apply Subtype.ext
        change V.f (chart.values z.val) = U.f (chart.values z.val)
        exact original_homogeneous X e E F free total U atZero gradedIntoZero n _
          (chart_grade rfl n z.val hg)
      simp only [Compatible.onH_mk, eqZ]
  change Function.Bijective ((wholeMap V.chain).onH n)
  rw [eqH]
  exact weakU n

#print axioms original_quasi
#print axioms oldZero
#print axioms original_homogeneous
end HigherReconstruction.PCDual.GZ.Literal.OriginalMarkedRead
end
