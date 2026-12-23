import HigherReconstruction.GZLiteralOriginal

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal.OriginalRawRead75
open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedQuotient
  HigherReconstruction.CompletedGinzburg HigherReconstruction.PCTensor
open HigherReconstruction.PCDual.Ordinary HigherReconstruction.PCDual.Unbounded
  HigherReconstruction.PCDual.Joint
open scoped Classical BigOperators

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

/-- The actual inverse on every completed array is tested on finitely supported
vectors; this identifies it without unfolding the choice in ofBijective. -/
theorem arrayInv75 (c : q.Path → k) :
    (chart (k:=k) (q:=q)).values.symm c = Finsupp.linearCombination k c := by
  apply (chart (k:=k) (q:=q)).values.injective
  exact (chart.values.apply_symm_apply c).trans (coordinate_lc c).symm

theorem arrayInvContinuous75 :
    @Continuous _ _ (productTopology (k:=k) (q:=q)) (weak k (Test k I J q))
      (chart (k:=k) (q:=q)).values.symm := by
  classical
  letI : TopologicalSpace (q.Path → k) := productTopology
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  letI : ContinuousAdd k := ⟨continuous_of_discreteTopology⟩
  apply continuous_point (fun (t : Dual k (Test k I J q)) (v : Test k I J q) => t v)
  intro v
  change Continuous (fun c : q.Path → k => (chart.values.symm c) v)
  simp only [arrayInv75]
  change Continuous (fun c : q.Path → k => ∑ p ∈ v.support, v p * c p)
  apply continuous_finset_sum v.support
  intro p _
  exact (show Continuous (fun a : k => v p * a) from continuous_of_discreteTopology).comp
    (point_continuous (fun (c : q.Path → k) p => c p) p)


/-- Converse to chart_grade, on the same graded dual. -/
theorem arrayInvGrade75 (E : CoefficientDifferential (k:=k) q)
    (n : ℤ) (c : q.Path → k) (hc : homogeneous n c) :
    (chart (k:=k) (q:=q)).values.symm c ∈ E.discreteModel.pc.C n := by
  classical
  intro j hj v hv
  have hs : ∀ p ∈ v.support, degree I J q p = j := (Finsupp.mem_supported ..).mp
    (show v ∈ inDegree k I J q j from hv)
  rw [arrayInv75]
  change (∑ p ∈ v.support, v p * c p) = 0
  apply Finset.sum_eq_zero
  intro p hp
  rw [hc p (fun he => hj ((hs p hp).symm.trans he)), mul_zero]

variable (E : CoefficientDifferential (k:=k) q) (e : I) (S : Ordinary.PC k)

/-- Raw.Hom places the target in its first data slot; its chain and this
coefficient map both run from the chosen path algebra TO the target S. -/
def coefficientsOfRaw75
    (r : (Raw.forget S).data.Hom (Raw.forget (E.differential.pc e)).data) :
    CoefficientArrow E e S where
  f := r.f.f.comp (chart (k:=k) (q:=q)).values.symm.toLinearMap
  cont := by
    letI : TopologicalSpace (q.Path → k) := productTopology (k:=k) (q:=q)
    letI : TopologicalSpace (Dual k (Raw.forget (E.differential.pc e)).V) :=
      weak k (Raw.forget (E.differential.pc e)).V
    letI : TopologicalSpace (Dual k (Raw.forget S).V) := weak k (Raw.forget S).V
    exact Continuous.comp (X := q.Path → k)
      (Y := Dual k (Raw.forget (E.differential.pc e)).V) (Z := Dual k (Raw.forget S).V)
      (f := fun a => (chart (k:=k) (q:=q)).values.symm a) (g := fun b => r.f.f b)
      r.cont (arrayInvContinuous75 (k:=k) (q:=q))
  grade := by
    intro n c hc
    have hx : (chart (k:=k) (q:=q)).values.symm c ∈
        (Raw.forget (E.differential.pc e)).space.pc.C n := arrayInvGrade75 E n c hc
    exact r.f.graded hx
  comm := by
    intro c
    change r.f.f (chart.values.symm (E.d c)) =
      S.space.data.pc.d (r.f.f (chart.values.symm c))
    have hd : chart.values.symm (E.d c) = E.discreteModel.pc.d (chart.values.symm c) := by
      apply (chart (k:=k) (q:=q)).values.injective
      simp only [E.d_coeff, LinearEquiv.apply_symm_apply]
    exact (congrArg r.f.f hd).trans (r.f.comm _)
  one := by
    change r.f.f (chart.values.symm (chart.values unit)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact r.one
  vertex := by
    change r.f.f (chart.values.symm (chart.values (vertex e))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact r.vertex
  mult := by
    intro x y
    change r.f.f (chart.values.symm (prod x y)) = S.data.μ.f
      (pairing (r.f.f (chart.values.symm x)) (r.f.f (chart.values.symm y)))
    have hm : chart.values.symm (prod x y) =
        (E.differential.algebra e).pointed.mul (chart.values.symm x) (chart.values.symm y) := by
      apply (chart (k:=k) (q:=q)).values.injective
      rw [LinearEquiv.apply_symm_apply, AlgebraData.mul_eq]
      change prod x y = chart.values (convolution (chart.values.symm x) (chart.values.symm y))
      simp only [CoefficientDifferential.coeff_mul, LinearEquiv.apply_symm_apply]
    rw [← AlgebraData.mul_eq]
    exact (congrArg r.f.f hm).trans (r.mult _ _)

theorem coefficientsOfRaw_read75
    (r : (Raw.forget S).data.Hom (Raw.forget (E.differential.pc e)).data)
    (x : Dual k (Test k I J q)) :
    (coefficientsOfRaw75 E e S r).f (chart.values x) = r.f.f x :=
  congrArg r.f.f (chart.values.symm_apply_apply x)

/-- Literal chain equality, not a quasi-isomorphism inferred from H⁰. -/
theorem coefficientsOfRaw_chain75
    (r : (Raw.forget S).data.Hom (Raw.forget (E.differential.pc e)).data) :
    (coefficientsOfRaw75 E e S r).chain = r.f := by
  have extf (a b : Chain (Raw.forget (E.differential.pc e)).space.pc
      (Raw.forget S).space.pc) (h : a.f = b.f) : a = b := by
    cases a with
    | mk x hx dx =>
      cases b with
      | mk y hy dy =>
        change x = y at h
        cases h
        rfl
  apply extf
  apply LinearMap.ext
  intro x
  exact coefficientsOfRaw_read75 E e S r x

section Original
variable {R Λ : Type u} [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    [Algebra R Λ] [IsScalarTower k R Λ] [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R Λ] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

/-- Taking the components of one augmented map over the SAME vertex algebra
gives all old idempotents. The only all-degree weak equivalence used is r. -/
theorem originalAugmentedRawCoefficients75 [Fintype I]
    (X : HAdjoin.Data k Λ) (e₀ : I) (E₀ : CoefficientDifferential (k:=k) (gamma q))
    (base : (I → k) →ₐ[k] Λ)
    (r : (Raw.forget (Canonical.start R X)).data.Hom
      (Raw.forget (E₀.differential.pc e₀)).data)
    (overBase : ∀ a : I → k,
      r.f.f (∑ i : I, a i • vertex (k:=k) (q:=gamma q) i) =
        (Canonical.presentation R X).E (base a)) :
    ∃ U : CoefficientArrow E₀ e₀ (Canonical.start R X),
      (∀ i, U.f (chart.values (vertex i)) =
        (Canonical.presentation R X).E (base (Pi.single i 1))) ∧ QuasiIso U.chain := by
  classical
  refine ⟨coefficientsOfRaw75 E₀ e₀ (Canonical.start R X) r, ?_, ?_⟩
  · intro i
    refine (coefficientsOfRaw_read75 E₀ e₀ (Canonical.start R X) r (vertex i)).trans ?_
    simpa [Pi.single_apply] using overBase (Pi.single i (1 : k))
  · rw [coefficientsOfRaw_chain75]
    exact r.quasi

end Original
#print axioms arrayInvContinuous75
#print axioms arrayInvGrade75
#print axioms coefficientsOfRaw_chain75
#print axioms originalAugmentedRawCoefficients75
end HigherReconstruction.PCDual.GZ.Literal.OriginalRawRead75
end
