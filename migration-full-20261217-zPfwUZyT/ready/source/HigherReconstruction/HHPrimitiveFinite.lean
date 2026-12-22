import HigherReconstruction.HHBarMap
import HigherReconstruction.CoefficientVanishing
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# §4, Lemma 4.4: actual normalized cochains and finite coefficients

The alphabet indexes a homogeneous basis of the suspension. R is the
acting coefficient algebra (in the application the enveloping algebra).
We derive the required finite composition tree from finite k-dimension;
the only coefficient comparison is for *simple* R-modules. In particular
no composition tree, exactness on a kernel, or surjectivity on cocycles
is supplied. Graded normalization is retained throughout, including
the allowed empty word in total degree zero.
-/

noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
  HigherReconstruction.Spine.Coefficients

universe u
variable {k R A : Type u} [Field k] [Ring R] [Algebra k R]
  {g : A → ℤ} {u₀ : A}
  {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Postcomposition preserves both the unit and weight conditions. -/
def post (g : A → ℤ) (u₀ : A) (p : ℤ) (f : V →ₗ[k] W) :
    cochains k V g u₀ p →+ cochains k W g u₀ p where
  toFun φ := ⟨f.comp φ.val, mem_cochains.mpr fun w hw => by
    rw [LinearMap.comp_apply, mem_cochains.mp φ.property w hw, map_zero]⟩
  map_zero' := Subtype.ext (LinearMap.ext fun _ => f.map_zero)
  map_add' x y := Subtype.ext (LinearMap.ext fun _ => f.map_add _ _)

@[simp] theorem post_apply (p : ℤ) (f : V →ₗ[k] W) (φ : cochains k V g u₀ p)
    (x : Words k A) : (post g u₀ p f φ).val x = f (φ.val x) := rfl

theorem post_surjective (g : A → ℤ) (u₀ : A) (p : ℤ) (f : V →ₗ[k] W)
    (hf : Function.Surjective f) : Function.Surjective (post g u₀ p f) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  intro z
  exact ⟨post g u₀ p s z, Subtype.ext (LinearMap.ext fun x =>
    LinearMap.congr_fun hs (z.val x))⟩

theorem post_injective (g : A → ℤ) (u₀ : A) (p : ℤ) (f : V →ₗ[k] W)
    (hf : Function.Injective f) : Function.Injective (post g u₀ p f) := by
  intro x y e
  exact Subtype.ext (LinearMap.ext fun w =>
    hf (LinearMap.congr_fun (congrArg Subtype.val e) w))

/-- A coefficient-natural differential on the *specified* normalized words.
The signs and the actual differential are fixed separately. These are
chain-level laws, not assumptions of exactness or vanishing. -/
structure Differential (k R : Type u) [Field k] [Ring R] [Algebra k R]
    (g : A → ℤ) (u₀ : A) where
  d : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    (p : ℤ), cochains k V g u₀ p →+ cochains k V g u₀ (p+1)
  sq : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    (p : ℤ) x, d V (p+1) (d V p x) = 0
  naturality : ∀ {V W : Type u} [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]
    (p : ℤ) (f : V →ₗ[R] W) x,
    post g u₀ (p+1) (f.restrictScalars k) (d V p x) =
      d W p (post g u₀ p (f.restrictScalars k) x)

namespace Differential
variable (D : Differential k R g u₀)
  [Module R V] [IsScalarTower k R V] [Module R W] [IsScalarTower k R W]

/-- Degree p+1 cohomology, matching HHArityCone.System.slice. -/
def slice (p : ℤ) (V : Type u) [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] : Slice where
  C := cochains k V g u₀ p
  D := cochains k V g u₀ (p+1)
  E := cochains k V g u₀ ((p+1)+1)
  d := D.d V p
  next := D.d V (p+1)
  square := D.sq V p

def map (p : ℤ) (f : V →ₗ[R] W) : Map (D.slice p V) (D.slice p W) where
  low := post g u₀ p (f.restrictScalars k)
  mid := post g u₀ (p+1) (f.restrictScalars k)
  high := post g u₀ ((p+1)+1) (f.restrictScalars k)
  comm := D.naturality p f
  commNext := D.naturality (p+1) f

def projection (p : ℤ) (f : V →ₗ[R] W) (hf : Function.Surjective f) :
    Projection (D.slice p V) (D.slice p W) where
  toMap := D.map p f
  onto := post_surjective g u₀ p (f.restrictScalars k) hf

/-- The restriction z ↦ z|ker(f) is literal pointwise corestriction of
normalized cochains. The left k-vector-space splitting used for onto
need not respect the bimodule actions and need not commute with d. -/
def kernel (p : ℤ) (f : V →ₗ[R] W) (hf : Function.Surjective f) :
    Kernel (D.slice p (LinearMap.ker f)) (D.projection p f hf) where
  inc := D.map p (LinearMap.ker f).subtype
  low x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact LinearMap.mem_ker.mp ((show cochains k (LinearMap.ker f) g u₀ p from x).val w).property
  mid y hy := by
    let z : cochains k V g u₀ (p+1) := y
    have hz : ∀ w, z.val w ∈ (LinearMap.ker f).restrictScalars k :=
      fun w => show f (z.val w) = 0 from LinearMap.congr_fun (congrArg Subtype.val hy) w
    let t := z.val.codRestrict ((LinearMap.ker f).restrictScalars k) hz
    have ht : t ∈ cochains k (LinearMap.ker f) g u₀ (p+1) :=
      mem_cochains.mpr fun w hw => Subtype.ext (mem_cochains.mp z.property w hw)
    exact ⟨⟨t, ht⟩, Subtype.ext (LinearMap.ext fun _ => rfl)⟩
  high := post_injective g u₀ ((p+1)+1) ((LinearMap.ker f).subtype.restrictScalars k)
    (Submodule.injective_subtype _)

/-- A separate kernel identification for the quotient V/N; this keeps
the induction hypothesis literally on N and not an isomorphic model. -/
def quotientKernel (p : ℤ) (N : Submodule R V) :
    Kernel (D.slice p N) (D.projection p N.mkQ N.mkQ_surjective) where
  inc := D.map p N.subtype
  low x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact (Submodule.Quotient.mk_eq_zero N).mpr
      ((show cochains k N g u₀ p from x).val w).property
  mid y hy := by
    let z : cochains k V g u₀ (p+1) := y
    have hz : ∀ w, z.val w ∈ N.restrictScalars k :=
      fun w => (Submodule.Quotient.mk_eq_zero N).mp
        (LinearMap.congr_fun (congrArg Subtype.val hy) w)
    let t := z.val.codRestrict (N.restrictScalars k) hz
    have ht : t ∈ cochains k N g u₀ (p+1) :=
      mem_cochains.mpr fun w hw => Subtype.ext (mem_cochains.mp z.property w hw)
    exact ⟨⟨t, ht⟩, Subtype.ext (LinearMap.ext fun _ => rfl)⟩
  high := post_injective g u₀ ((p+1)+1) (N.subtype.restrictScalars k)
    (Submodule.injective_subtype N)

variable {I : Type*} {Ext : I → Type*}

/-- This is the only cohomology comparison input. Its domain is
restricted to finite simple modules for the full acting algebra R. -/
def SimpleComparison (p : ℤ) (Ext : I → Type*) : Prop :=
  ∀ (S : Type u) [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
    [FiniteDimensional k S] [IsSimpleModule R S], ∃ i, Nonempty ((D.slice p S).H ≃ Ext i)

/-- A coatom among invariant subspaces gives an actual simple quotient.
The invariant subspace has strictly smaller k-dimension, so the process
terminates. Neither R nor the tensor-word spaces need be finite. -/
theorem finite_factors {p : ℤ} (cmp : D.SimpleComparison p Ext)
    (V : Type u) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] : FiniteFactors Ext (D.slice p V) := by
  classical
  suffices ∀ n : ℕ, ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module R M]
      [IsScalarTower k R M] [FiniteDimensional k M], Module.finrank k M ≤ n →
      FiniteFactors Ext (D.slice p M) from this _ V le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ _ _ hn
    rcases subsingleton_or_nontrivial M with h | h
    · letI := h
      apply FiniteFactors.zero
      exact ⟨fun x y => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    · letI := h
      letI : IsNoetherian R M := isNoetherian_of_tower k inferInstance
      obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule R M)
      letI : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
      letI : FiniteDimensional k N := FiniteDimensional.of_injective
        (N.subtype.restrictScalars k) N.injective_subtype
      have ht : N.restrictScalars k ≠ ⊤ := fun e =>
        hN.ne_top ((Submodule.restrictScalars_eq_top_iff k R M).mp e)
      have dec : Module.finrank k N < n :=
        (Submodule.finrank_lt ht).trans_le hn
      obtain ⟨i, ⟨e⟩⟩ := cmp (M ⧸ N)
      exact .extension _ (D.quotientKernel p N) (ih _ dec N le_rfl) (.simple i e)

theorem finite_exact {p : ℤ} (cmp : D.SimpleComparison p Ext)
    (bound : ∀ i, Subsingleton (Ext i))
    (V : Type u) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] : (D.slice p V).Exact :=
  (D.finite_factors cmp V).vanish bound

#print axioms kernel
#print axioms quotientKernel
#print axioms finite_factors
#print axioms finite_exact
end Differential
end HigherReconstruction.HHPrimitive

