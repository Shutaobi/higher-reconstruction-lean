import HigherReconstruction.PeifferExtCyclic

/-!
# Right endomorphism modules represented by concrete homomorphisms
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u v w
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 32000
variable {R : Type u} [CommRing R] {U : Type u} {X : Type w} {Y : Type v}
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]


local notation "D" => (Module.End R U)ᵐᵒᵖ

def right_action : Module D (U →ₗ[R] X) where
  smul a f := f.comp a.unop
  one_smul _ := LinearMap.ext fun _ => rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  smul_zero _ := rfl
  add_smul a b f := LinearMap.ext fun u => map_add f (a.unop u) (b.unop u)
  zero_smul f := LinearMap.ext fun _ => map_zero f

attribute [local instance] right_action

def post (f : X →ₗ[R] Y) : (U →ₗ[R] X) →ₗ[D] (U →ₗ[R] Y) where
  toFun g := f.comp g
  map_add' g h := LinearMap.ext fun u => map_add f (g u) (h u)
  map_smul' _ _ := rfl

def matrix {ι : Type v} :
    (U →ₗ[R] (ι → U)) ≃ₗ[D] (ι → D) where
  toFun g i := MulOpposite.op ((LinearMap.proj i).comp g)
  invFun a := LinearMap.pi fun i => (a i).unop
  left_inv _ := LinearMap.ext fun _ => rfl
  right_inv _ := funext fun _ => rfl
  map_add' _ _ := funext fun _ => rfl
  map_smul' _ _ := funext fun _ => rfl

theorem post_split (i : X →ₗ[R] Y) (p : Y →ₗ[R] X)
    (e : ∀ x, p (i x) = x) [Module.Projective D (U →ₗ[R] Y)] :
    Module.Projective D (U →ₗ[R] X) := by
  refine Module.Projective.of_split (post i) (post p) ?_
  exact LinearMap.ext fun g => LinearMap.ext fun u => e (g u)

theorem post_id : Module.Projective D (U →ₗ[R] U) := by
  let e : D ≃ₗ[D] (U →ₗ[R] U) := {
    toFun := MulOpposite.unop
    invFun := MulOpposite.op
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv e

theorem post_prod [Module.Projective D (U →ₗ[R] X)] [Module.Projective D (U →ₗ[R] Y)] :
    Module.Projective D (U →ₗ[R] (X × Y)) := by
  let e : ((U →ₗ[R] X) × (U →ₗ[R] Y)) ≃ₗ[D] (U →ₗ[R] (X × Y)) := {
    toFun a := a.1.prod a.2
    invFun a := ((LinearMap.fst R X Y).comp a,(LinearMap.snd R X Y).comp a)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv e

#print axioms post_split
#print axioms post_id
#print axioms post_prod
#print axioms matrix

end HigherReconstruction.FiniteQuotient.Central

