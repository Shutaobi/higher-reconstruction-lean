import HigherReconstruction.PeifferSyzygy
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Enough injectives over an arbitrary field algebra, in the same universe
The coinduced module consists of k-linear maps from A; the left
A-action is by precomposition with right multiplication. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable (k A M : Type u) [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M]

structure Embedding where
  J : Type u
  [add : AddCommGroup J]
  [mod : Module A J]
  [inj : Module.Injective A J]
  ι : M →ₗ[A] J
  mono : Function.Injective ι

attribute [instance] Embedding.add Embedding.mod Embedding.inj

section
variable [Module k M] [IsScalarTower k A M]

def coind : Module A (A →ₗ[k] M) where
  smul a f := f.comp (LinearMap.mulRight k a)
  one_smul f := LinearMap.ext fun x => congrArg f (mul_one x)
  mul_smul a b f := LinearMap.ext fun x => congrArg f (mul_assoc x a b).symm
  zero_smul f := LinearMap.ext fun x =>
    (congrArg f (mul_zero x)).trans (map_zero f)
  add_smul a b f := LinearMap.ext fun x =>
    (congrArg f (mul_add x a b)).trans (map_add f _ _)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] coind

theorem coindAct {V : Type u} [AddCommGroup V] [Module k V] (a : A) (f : A →ₗ[k] V) (x : A) : (a • f) x = f (x*a) := rfl

def coindMap : M →ₗ[A] (A →ₗ[k] M) where
  toFun x := {
    toFun a := a • x
    map_add' a b := add_smul a b x
    map_smul' c a := smul_assoc c a x }
  map_add' x y := LinearMap.ext fun a => smul_add a x y
  map_smul' b x := LinearMap.ext fun a => (mul_smul a b x).symm

theorem coind_mono : Function.Injective (coindMap k A M) := by
  intro x y e
  have h : (1:A) • x = (1:A) • y := LinearMap.congr_fun e 1
  rwa [one_smul,one_smul] at h

omit [Module A M] [IsScalarTower k A M] in
theorem coind_injective : Module.Injective A (A →ₗ[k] M) := by
  apply Module.Baer.injective
  intro I f
  let F : I →ₗ[k] M := {
    toFun x := f x 1
    map_add' x y := by rw [map_add]; rfl
    map_smul' c x := by
      change f (c • x) 1 = c • f x 1
      rw [← IsScalarTower.algebraMap_smul A c x,map_smul,coindAct,one_mul,
        Algebra.algebraMap_eq_smul_one,map_smul] }
  obtain ⟨r,e⟩ := (I.subtype.restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr I.subtype_injective)
  let g : A →ₗ[A] (A →ₗ[k] M) := LinearMap.id.smulRight (F.comp r)
  refine ⟨g,fun x hx => LinearMap.ext fun a => ?_⟩
  have h : r (a*x) = a • (⟨x,hx⟩:I) := LinearMap.congr_fun e (a • (⟨x,hx⟩:I))
  change f (r (a*x)) 1 = f ⟨x,hx⟩ a
  rw [h,map_smul,coindAct,one_mul]
end

def enough : Embedding A M := by
  letI := Module.compHom M (algebraMap k A)
  letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := coind k A M
  exact {
    J := (A →ₗ[k] M)
    mod := coind k A M
    inj := coind_injective k A M
    ι := coindMap k A M
    mono := coind_mono k A M }

#print axioms coind_injective
#print axioms enough
end HigherReconstruction.FiniteQuotient

