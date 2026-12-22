import HigherReconstruction.HR67GZCanonicalArrowWeak

/-! Concentration ingress for the same canonical original arrow: external
comparison is needed only to supply the cohomology of the actual native
source away from zero. The checked H⁰ comparison and the literal
degree-zero target are unchanged, and no Raw zigzag is an input here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open Ordinary Unbounded Joint
open scoped Classical
universe u
variable {k I J R Λ : Type u} [Field k] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

variable (R)

theorem CoefficientArrow.quasiIso_of_zero_of_source_offzero
    (X : HAdjoin.Data k Λ) {e : I} {E : CoefficientDifferential (k:=k) q}
    (F : CoefficientArrow E e (Canonical.start R X))
    (atZero : Function.Bijective ((wholeMap F.chain).onH 0))
    (offZero : ∀ n : ℤ, n ≠ 0 →
      ∀ x : (whole (Raw.forget (E.differential.pc e)).space.pc).H n, x = 0) :
    QuasiIso F.chain := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact atZero
  let P : Raw k := Raw.forget (Canonical.start R X)
  have hz (z : (whole P.space.pc).Z n) : z = 0 :=
    Subtype.ext ((start_single R X).other hn z.property.1)
  have hzero (y : (whole P.space.pc).H n) : y = 0 := by
    obtain ⟨z, hr⟩ := ((whole P.space.pc).Bd n).mkQ_surjective y
    rw [← hr, hz z, map_zero]
  constructor
  · intro a b _
    exact (offZero n hn a).trans (offZero n hn b).symm
  · intro y
    exact ⟨0, (map_zero ((wholeMap F.chain).onH n)).trans (hzero y).symm⟩

variable [Fintype I] (X : HAdjoin.Data k Λ) {e : I}
    (E : CoefficientDifferential (k:=k) q)
local notation "𝓂" => IsLocalRing.maximalIdeal R

theorem canonicalHZeroCoefficientArrow_quasiIso_of_source_offzero
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (offZero : ∀ n : ℤ, n ≠ 0 →
      ∀ x : (whole (Raw.forget (E.differential.pc e)).space.pc).H n, x = 0) :
    QuasiIso (canonicalHZeroCoefficientArrow R X E v α cont marked free total).chain :=
  CoefficientArrow.quasiIso_of_zero_of_source_offzero R X
    (canonicalHZeroCoefficientArrow R X E v α cont marked free total)
    (canonicalHZeroCoefficientArrow_onH_zero_bijective R X E v α cont marked free total) offZero

#print axioms CoefficientArrow.quasiIso_of_zero_of_source_offzero
#print axioms canonicalHZeroCoefficientArrow_quasiIso_of_source_offzero
end HigherReconstruction.PCDual.GZ.Literal
end
