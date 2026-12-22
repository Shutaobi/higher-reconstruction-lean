import HigherReconstruction.PCBarCompare
import HigherReconstruction.CompletedBarFiniteRingJets
import HigherReconstruction.CompletedBarFiniteModuleJets

/-!
# Finite-dimensionality at ALL open quotient tensor pairs

Over R the residual tensor is considered over k via k → R. Finite jets
are proved by reduction to the visible arrays, not assumed for arbitrary
open quotients. We also close the finite-presentation, adic completeness
and finite-dimensionality hypotheses on the actual completed bar terms.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarFiniteAdic
open HigherReconstruction.CompletedBarFiniteRingJets
open HigherReconstruction.CompletedBarFiniteModuleJets
open scoped TensorProduct
universe u
variable {R P M : Type u} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable {F : Basis R P} {G : Basis R M}

theorem down_surj {a b : Pair F G} (h : a ≤ b) : Function.Surjective (PCTensor.down h) := by
  intro x
  obtain ⟨z,rfl⟩ := proj_surj _ x
  exact ⟨proj a z,down_proj h z⟩

section Field
variable {k : Type u} [Field k]
  {L V : Type u} [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  {X Y : ℕ → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
  (C : Chart k L X) (D : Chart k V Y)

theorem field_open_finite [∀ n, FiniteDimensional k (X n)] [∀ n, FiniteDimensional k (Y n)]
    (a : Pair C.basis D.basis) : FiniteDimensional k (Jet a) := by
  obtain ⟨n,h⟩ := cofinal _ _ a
  letI : FiniteDimensional k (Jet (diag C.basis D.basis n)) :=
    Module.Finite.of_surjective (C.fibers D n).symm.toLinearMap (C.fibers D n).symm.surjective
  exact Module.Finite.of_surjective (PCTensor.down h) (down_surj h)
end Field

section OverRing
variable (k : Type u) [Field k] [Algebra k R] {A : Type u} (I : Ideal R)
  (E : P ≃ₗ[R] (A → R)) (b : A → ℕ)
  [Module k M] [IsScalarTower k R M]

theorem ring_open_finite [∀ n, Finite (Seen b n)] [∀ i, FiniteDimensional k (ModuleQuot R M I i)]
    (a : Pair (prodBasis I E b) (adicBasis I M)) :
    letI := Module.compHom (Jet a) (algebraMap k R)
    FiniteDimensional k (Jet a) := by
  letI := Module.compHom (Jet a) (algebraMap k R)
  obtain ⟨n,h⟩ := cofinal _ _ a
  let e := squareEquiv I E b M n
  let g := (PCTensor.down h).comp e.symm.toLinearMap
  let f : (Seen b n → ModuleQuot R M I n) →ₗ[k] Jet a :=
    { toFun := g
      map_add' := fun x y => g.map_add x y
      map_smul' := fun c x => by
        change g (c • x) = (algebraMap k R c) • g x
        rw [← g.map_smul,algebraMap_smul] }
  exact Module.Finite.of_surjective f ((down_surj h).comp e.symm.surjective)
end OverRing

namespace Bar
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)
variable [IsNoetherianRing R] [Module.Finite R N] [Module.Finite R M]
  [FiniteDimensional k (R ⧸ I)] [IsAdicComplete I R]
attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

omit [IsAdicComplete I R] in
theorem k_open_finite (q : ℕ) (a : Pair (leftChart k R N I q).basis (moduleChart k R M I).basis) :
    FiniteDimensional k (Jet a) := by
  letI : ∀ i, FiniteDimensional k (RingQuot R I i) := finite_ring_jets I
  letI := finite_dimensional_module_quotient k R N I
  letI := finite_dimensional_module_quotient k R M I
  exact field_open_finite (leftChart k R N I q) (moduleChart k R M I) a

theorem base_finite (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ) :
    letI : ∀ i, FiniteDimensional k (RingQuot R I i) := finite_ring_jets I
    letI := finite_dimensional_module_quotient k R N I
    Function.Bijective (fill k R N M I q) ∧
      ∀ a : Pair (prodBasis I (coordinatesR k R N I q) (arrival k R N I q)) (adicBasis I M),
        letI := Module.compHom (Jet a) (algebraMap k R)
        FiniteDimensional k (Jet a) := by
  letI : ∀ i, FiniteDimensional k (RingQuot R I i) := finite_ring_jets I
  letI := finite_dimensional_module_quotient k R N I
  letI := finite_dimensional_module_quotient k R M I
  exact ⟨finite_comparison I (coordinatesR k R N I q) (arrival k R N I q) M hI,
    ring_open_finite k I (coordinatesR k R N I q) (arrival k R N I q)⟩

#print axioms field_open_finite
#print axioms ring_open_finite
#print axioms k_open_finite
#print axioms base_finite
end Bar
end HigherReconstruction.PCTensor

