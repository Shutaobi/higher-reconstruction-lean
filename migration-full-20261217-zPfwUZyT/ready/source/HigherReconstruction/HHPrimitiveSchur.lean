import HigherReconstruction.HHPrimitiveEnveloping

/-!
# §4.4: Schur's lemma and finite multiplicity evaluation

A direct proof of the simple-bimodule classification avoids any
assumption that the algebra is basic and any appeal to a radical
calculation. The external eigenvector theorem below is the only field
input. The density statement is proved here by splitting submodules
of a finite product of copies of a simple module.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open Module
universe u

/-- Standard external linear algebra over an algebraically closed field.
In mathlib 4.24.0, import Mathlib.LinearAlgebra.Eigenspace.Triangularizable,
then use Module.End.exists_eigenvalue, HasEigenvalue.exists_hasEigenvector,
and Module.End.mem_eigenspace_iff. This input mentions no bimodules. -/
def EigenInput (k : Type u) [Field k] : Prop :=
  ∀ (T : Type u) [AddCommGroup T] [Module k T] [FiniteDimensional k T] [Nontrivial T]
    (f : T →ₗ[k] T), ∃ μ : k, ∃ x : T, x ≠ 0 ∧ f x = μ • x

variable {k B V T S : Type u} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V]
  [AddCommGroup T] [Module k T] [Module B T] [IsScalarTower k B T] [FiniteDimensional k T]
  [AddCommGroup S] [Module k S] [FiniteDimensional k S]

/-- Simple quotients via maximal invariant subspaces, with no appeal
to finite dimension of the acting algebra. -/
theorem simple_quotient (k : Type u) [Field k] (B V : Type u) [Ring B] [Algebra k B]
    [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V]
    [FiniteDimensional k V] [Nontrivial V] :
    ∃ U : Submodule B V, IsSimpleModule B (V ⧸ U) := by
  letI : IsNoetherian B V := isNoetherian_of_tower k inferInstance
  obtain ⟨U,hU⟩ := IsCoatomic.exists_coatom (Submodule B V)
  exact ⟨U, isSimpleModule_iff_isCoatom.mpr hU⟩

theorem simple_submodule (k : Type u) [Field k] (B V : Type u) [Ring B] [Algebra k B]
    [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V]
    [FiniteDimensional k V] [Nontrivial V] :
    ∃ U : Submodule B V, IsSimpleModule B U := by
  classical
  let P : ℕ → Prop := fun n => ∃ U : Submodule B V, U ≠ ⊥ ∧ finrank k U = n
  have nonempty : ∃ n, P n := ⟨_, ⊤, top_ne_bot, rfl⟩
  obtain ⟨U, hu, hdim⟩ := Nat.find_spec nonempty
  refine ⟨U, isSimpleModule_iff_isAtom.mpr ⟨hu, ?_⟩⟩
  intro W lt
  by_contra hw
  have low := Nat.find_min' nonempty (show P (finrank k W) from ⟨W, hw, rfl⟩)
  have strict : W.restrictScalars k < U.restrictScalars k :=
    lt_iff_le_and_ne.mpr ⟨fun _ hx => lt.le hx, fun h =>
      lt.ne ((Submodule.restrictScalars_injective k B V) h)⟩
  have dec : finrank k W < finrank k U := Submodule.finrank_lt_finrank_of_lt strict
  omega

variable [IsSimpleModule B T] (eig : EigenInput k)

include eig in
/-- On a finite-dimensional simple module the eigenspace is invariant,
nonzero and hence the entire module. -/
theorem schur (f : T →ₗ[B] T) : ∃ c : k, ∀ t : T, f t = c • t := by
  letI := IsSimpleModule.nontrivial B T
  obtain ⟨μ, x, nx, hx⟩ := eig T (f.restrictScalars k)
  let d : T →ₗ[B] T := f - μ • LinearMap.id
  have hx' : x ∈ LinearMap.ker d := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)
  have ne : LinearMap.ker d ≠ ⊥ := fun e => nx (show x ∈ (⊥ : Submodule B T) from e ▸ hx')
  have top := (eq_bot_or_eq_top (LinearMap.ker d)).resolve_left ne
  exact ⟨μ, fun y => sub_eq_zero.mp
    (LinearMap.mem_ker.mp (show y ∈ LinearMap.ker d from top.symm ▸ Submodule.mem_top))⟩

include eig in
/-- Every intertwining functional on finitely many simple summands has
scalar coordinate coefficients. -/
theorem scalar_components {ι : Type*} [Fintype ι] (L : (ι → T) →ₗ[B] T) :
    ∃ c : ι → k, ∀ x, L x = ∑ i, c i • x i := by
  classical
  choose c hc using fun i : ι => schur eig (L.comp (LinearMap.single B (fun _ => T) i))
  refine ⟨c, ?_⟩
  intro x
  calc
    L x = L (∑ i, Pi.single i (x i)) := congrArg L (Finset.univ_sum_single x).symm
    _ = ∑ i, c i • x i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hc i _

omit [Module k V] [IsScalarTower k B V] in
include eig in
/-- Finite simultaneous evaluation: failure of surjectivity would give
a nonzero intertwining functional, hence a forbidden scalar relation. -/
theorem evaluation_family {ι : Type*} [Fintype ι] (a : ι → V →ₗ[B] T)
    (ind : LinearIndependent k a) : Function.Surjective (LinearMap.pi a) := by
  classical
  let U := LinearMap.range (LinearMap.pi a)
  obtain ⟨W,hW⟩ := exists_isCompl U
  let P : (ι → T) →ₗ[B] ι → T := Submodule.IsCompl.projection hW.symm
  have killed (x : V) : P (LinearMap.pi a x) = 0 :=
    (Submodule.IsCompl.projection_apply_eq_zero_iff hW.symm).mpr (LinearMap.mem_range_self _ _)
  have all_zero (j : ι) : ∀ y, P y j = 0 := by
    let L : (ι → T) →ₗ[B] T := (LinearMap.proj j).comp P
    obtain ⟨c,hc⟩ := scalar_components eig L
    have rel : ∑ i, c i • a i = 0 := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, LinearMap.zero_apply]
      change (∑ i, c i • (LinearMap.pi a x) i) = 0
      rw [← hc]
      change P (LinearMap.pi a x) j = 0
      rw [killed]
      rfl
    have hz := Fintype.linearIndependent_iff.mp ind c rel
    intro y
    change L y = 0
    simp [hc,hz]
  intro y
  have hy : P y = 0 := funext fun i => all_zero i y
  exact (Submodule.IsCompl.projection_apply_eq_zero_iff hW.symm).mp hy

omit [IsSimpleModule B T] in
/-- Finite dimensionality is transfer by injection into ordinary
k-linear maps, not an assumption of freeness over B. -/
theorem finite_Hom [FiniteDimensional k V] : FiniteDimensional k (V →ₗ[B] T) :=
  FiniteDimensional.of_injective (LinearMap.restrictScalarsₗ k B V T k)
    (LinearMap.restrictScalars_injective k)

def evaluation (j : S →ₗ[k] (V →ₗ[B] T)) : V →ₗ[k] S →ₗ[k] T where
  toFun v := {
    toFun := fun s => j s v
    map_add' := fun s t => by simp
    map_smul' := fun a s => by simp }
  map_add' v w := LinearMap.ext fun s => (j s).map_add _ _
  map_smul' a v := LinearMap.ext fun s => (j s).map_smul_of_tower a _

include eig in
theorem evaluation_surjective (j : S →ₗ[k] (V →ₗ[B] T)) (inj : Function.Injective j) :
    Function.Surjective (evaluation j) := by
  let b := finBasis k S
  intro y
  obtain ⟨v, hv⟩ := evaluation_family (ι := Fin (finrank k S)) eig (j ∘ b)
    (b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr inj)) (fun i => y (b i))
  exact ⟨v, b.ext fun i => congrFun hv i⟩

#print axioms simple_submodule
#print axioms schur
#print axioms evaluation_family
#print axioms evaluation_surjective
end HigherReconstruction.HHPrimitive

