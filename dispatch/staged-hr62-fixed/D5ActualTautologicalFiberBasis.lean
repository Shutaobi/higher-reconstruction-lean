import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A basis of the given tautological fiber may be extracted from the
literal evaluated path columns of its given 0-generated presentation.
This is selection of actual paths; no unrelated frame is introduced. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

def actualTautologicalFiberColumn {K A M : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M]
    (ρ : A →ₐ[K] Module.End K M) (j₀ : K →ₗ[K] M) (a : A) : M :=
  ρ a (j₀ 1)

theorem actualTautologicalFiberColumn_basis
    {K A M I : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    (ρ : A →ₐ[K] Module.End K M) (j₀ : K →ₗ[K] M) (path : I → A)
    (all : Submodule.span K (Set.range (fun i => actualTautologicalFiberColumn ρ j₀ (path i))) = ⊤) :
    ∃ (n : ℕ) (selected : Fin n → I) (b : Module.Basis (Fin n) K M),
      Function.Injective selected ∧ ∀ i, b i = actualTautologicalFiberColumn ρ j₀ (path (selected i)) := by
  classical
  let v (i : I) : M := actualTautologicalFiberColumn ρ j₀ (path i)
  obtain ⟨ι, a, ha, span, independent⟩ := exists_linearIndependent' K v
  have full : Submodule.span K (Set.range (v ∘ a)) = ⊤ := span.trans all
  letI : Finite ι := independent.finite
  letI : Fintype ι := Fintype.ofFinite ι
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let b := Module.Basis.mk independent (top_le_iff.mpr full)
  refine ⟨n, a ∘ e.symm, b.reindex e, ha.comp e.symm.injective, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.mk_apply _ _ _

theorem actualTautologicalFiberColumn_otherVertex_zero
    {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
    (ρ : A →ₐ[K] Module.End K M) (j₀ : K →ₗ[K] M) (p₀ : M →ₗ[K] K)
    (e₀ e a : A) (orth : e₀ * e = 0) (split : Function.LeftInverse p₀ j₀)
    (mark : ρ e₀ = j₀.comp p₀) :
    p₀ (actualTautologicalFiberColumn ρ j₀ (e * a)) = 0 := by
  let y := actualTautologicalFiberColumn ρ j₀ (e * a)
  have proj : p₀ (ρ e₀ y) = p₀ y := by
    have action := LinearMap.congr_fun mark y
    change ρ e₀ y = j₀ (p₀ y) at action
    exact (congrArg (fun v : M => p₀ v) action).trans (split (p₀ y))
  have killed : ρ e₀ y = 0 := by
    change ρ e₀ (ρ (e * a) (j₀ 1)) = 0
    calc
      _ = ρ (e₀ * (e * a)) (j₀ 1) :=
        (congrArg (fun z : Module.End K M => z (j₀ 1)) (ρ.map_mul e₀ (e * a))).symm
      _ = 0 := by simp only [← mul_assoc, orth, zero_mul, map_zero, LinearMap.zero_apply]
  exact proj.symm.trans (by rw [killed, map_zero])

#print axioms actualTautologicalFiberColumn_basis
#print axioms actualTautologicalFiberColumn_otherVertex_zero
end HigherReconstruction.D5ActualAffine
end
