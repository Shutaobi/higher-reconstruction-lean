import HigherReconstruction.PaperJoins.Sec051ActualGammaEndFromBothInjectives
import Mathlib.LinearAlgebra.Basis.VectorSpace

/- Enough injectives in the actual central k-algebra case, without the
categorical Ext-colimit infrastructure. The adjunction is the elementary
evaluation-at-1 coinduction, so no extra existence premise is introduced. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u
variable {k Z V : Type u} [Field k] [CommRing Z] [Algebra k Z]
    [AddCommGroup V] [Module k V]

def fieldCoinducedZModule51 : Module Z (Z →ₗ[k] V) where
  smul z f := f.comp (LinearMap.mulRight k z)
  one_smul f := LinearMap.ext fun z => congrArg f (mul_one z)
  mul_smul a b f := LinearMap.ext fun z => congrArg f (mul_assoc z a b).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b f := LinearMap.ext fun z => by
    change f (z*(a+b)) = f (z*a) + f (z*b)
    rw [mul_add,map_add]
  zero_smul f := LinearMap.ext fun z => by
    change f (z*0) = 0
    rw [mul_zero,map_zero]
attribute [local instance] fieldCoinducedZModule51

section Adjunction
variable {N : Type u} [AddCommGroup N] [Module Z N]

/-- The transpose of a k-linear map on the same Z-module, not a selected
equivalence to a Čech coefficient. -/
def fieldCoinduceFromEvaluation51
    (q : letI := Module.compHom N (algebraMap k Z); N →ₗ[k] V) :
    N →ₗ[Z] (Z →ₗ[k] V) := by
  letI : Module k N := Module.compHom N (algebraMap k Z)
  exact {
    toFun := fun x => {
      toFun := fun z => q (z • x),
      map_add' := fun a b => by rw [add_smul,map_add],
      map_smul' := fun r z => by
        change q ((r • z) • x) = r • q (z • x)
        rw [Algebra.smul_def]
        rw [mul_smul]
        exact q.map_smul r (z • x) },
    map_add' := fun x y => LinearMap.ext fun z => by
      change q (z • (x+y)) = q (z • x) + q (z • y)
      rw [smul_add,map_add],
    map_smul' := fun a x => LinearMap.ext fun z => by
      change q (z • (a • x)) = q ((z*a) • x)
      rw [mul_smul] }

/-- Evaluation at 1 of a genuine Z-linear map is k-linear on restriction. -/
def fieldCoinducedEvaluation51 (g : N →ₗ[Z] (Z →ₗ[k] V)) :
    letI := Module.compHom N (algebraMap k Z); N →ₗ[k] V := by
  letI : Module k N := Module.compHom N (algebraMap k Z)
  exact {
    toFun := fun x => g x 1,
    map_add' := fun x y => congrArg (fun l : Z →ₗ[k] V => l 1) (g.map_add x y),
    map_smul' := fun r x => by
      calc
        _ = ((algebraMap k Z r) • g x) 1 :=
          congrArg (fun l : Z →ₗ[k] V => l 1) (g.map_smul (algebraMap k Z r) x)
        _ = g x (algebraMap k Z r) := by
          change g x (1 * algebraMap k Z r) = _
          rw [one_mul]
        _ = _ := by
          simpa only [Algebra.smul_def,mul_one] using (g x).map_smul r (1:Z) }
end Adjunction

/-- True Z-injectivity of Hom_k(Z,V). Extend the evaluation on X by the
actual k-linear retraction of an injective map X→Y, then transpose back. -/
theorem fieldCoinducedInjective51 : Module.Injective Z (Z →ₗ[k] V) where
  out X Y _ _ _ _ f hf g := by
    letI : Module k X := Module.compHom X (algebraMap k Z)
    letI : Module k Y := Module.compHom Y (algebraMap k Z)
    let fK : X →ₗ[k] Y := {
      toFun := f, map_add' := f.map_add,
      map_smul' := fun r x => f.map_smul (algebraMap k Z r) x }
    have hfK : Function.Injective fK := hf
    obtain ⟨r,hr⟩ := fK.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfK)
    let g0 : X →ₗ[k] V := fieldCoinducedEvaluation51 g
    let q : Y →ₗ[k] V := g0.comp r
    refine ⟨fieldCoinduceFromEvaluation51 q, ?_⟩
    intro x
    apply LinearMap.ext
    intro z
    change q (z • f x) = g x z
    calc
      _ = q (f (z • x)) := congrArg q (f.map_smul z x).symm
      _ = g0 (z • x) := congrArg g0 (LinearMap.congr_fun hr (z • x))
      _ = g (z • x) 1 := rfl
      _ = (z • g x) 1 := congrArg (fun l : Z →ₗ[k] V => l 1) (g.map_smul z x)
      _ = _ := by
        change g x (1*z) = g x z
        rw [one_mul]

section Embedding
variable (k Z) (N : Type u) [AddCommGroup N] [Module Z N]

/-- A real injective embedding retaining its actual target and instances. -/
structure FieldCoinducedEmbedding51 where
  E : Type u
  [group : AddCommGroup E]
  [mod : Module Z E]
  [inj : Module.Injective Z E]
  hom : N →ₗ[Z] E
  mono : Function.Injective hom
attribute [instance] FieldCoinducedEmbedding51.group FieldCoinducedEmbedding51.mod FieldCoinducedEmbedding51.inj

def fieldCoinducedEmbedding51 : FieldCoinducedEmbedding51 Z N := by
  letI : Module k N := Module.compHom N (algebraMap k Z)
  let E := Z →ₗ[k] N
  letI : Module.Injective Z E := fieldCoinducedInjective51
  let j : N →ₗ[Z] E := fieldCoinduceFromEvaluation51 (LinearMap.id : N →ₗ[k] N)
  refine { E := E, hom := j, mono := ?_ }
  intro x y hxy
  have h := congrArg (fun l : E => l 1) hxy
  change (1:Z) • x = (1:Z) • y at h
  simpa only [one_smul] using h
end Embedding

#print axioms fieldCoinducedInjective51
#print axioms fieldCoinducedEmbedding51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
