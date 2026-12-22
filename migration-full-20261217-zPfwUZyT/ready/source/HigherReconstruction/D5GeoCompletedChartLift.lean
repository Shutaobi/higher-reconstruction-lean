import Mathlib.RingTheory.TensorProduct.Basic

/-! The pullback of a chart to an affine disk over a fixed polynomial
target, then to a second algebra.  No flatness over the surface or over
the disk morphism is used here.  This is the change-of-presentation
calculation, before any invocation of the Čech exactness or regularity
input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open TensorProduct
universe u
section
variable {R A X Y : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module A Y]

def extend (f : X →+ Y) (h : ∀ (s : R) (x : X), f (s • x) = (algebraMap R A s) • f x) :
    A ⊗[R] X →ₗ[A] Y := by
  letI : Module R Y := Module.compHom Y (algebraMap R A)
  letI : IsScalarTower R A Y :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g : X →ₗ[R] Y := { f with map_smul' := h }
  exact g.liftBaseChange A

theorem extend_tmul (f : X →+ Y) (h : ∀ (s : R) (x : X), f (s • x) = (algebraMap R A s) • f x)
    (a : A) (x : X) : extend f h (a ⊗ₜ[R] x) = a • f x := rfl

theorem one_tmul_scale (r : R) (x : X) :
    (1 : A) ⊗ₜ[R] (r • x) = (algebraMap R A r) • ((1 : A) ⊗ₜ[R] x) := by
  rw [←TensorProduct.smul_tmul,TensorProduct.smul_tmul',Algebra.smul_def]
  rfl
end

section
variable {B O U D Z : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z]
  {N : Type u} [AddCommGroup N] [Module B N] [Module U N] [IsScalarTower B U N]
  [Module D (O ⊗[B] N)] [IsScalarTower O D (O ⊗[B] N)]

/-- A check on generators rather than an assumed isomorphism of chart
fields. Later D is the actual surface over O, U the polynomial target
with the original Cartan coefficients. -/
structure Square (B O U D Z : Type u) [CommRing B] [CommRing O] [CommRing U] [CommRing D]
    [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z] where
  σ : U →+* D
  coeff : ∀ b : B, σ (algebraMap B U b) = algebraMap O D (algebraMap B O b)
  fixed : ∀ u : U, algebraMap U Z u = algebraMap D Z (σ u)
  generated : ∀ P : D → Prop, (∀ a : O, P (algebraMap O D a)) →
      (∀ u : U, P (σ u)) → (∀ d e, P d → P e → P (d + e)) →
      (∀ d e, P d → P e → P (d * e)) → ∀ d : D, P d

variable (L : Square B O U D Z)

/-- The original coordinate acts on the original (unextended) section.
This is a scalar action rule, not an equality on cohomology or on a
chosen isomorphic chart. -/
def Original (N : Type u) [AddCommGroup N] [Module B N] [Module U N]
    [Module D (O ⊗[B] N)] : Prop :=
  ∀ u : U, ∀ n : N, L.σ u • ((1 : O) ⊗ₜ[B] n) = (1 : O) ⊗ₜ[B] (u • n)

def point (_L : Square B O U D Z) : O →+* Z := (algebraMap D Z).comp (algebraMap O D)

def diskLift (L : Square B O U D Z) (N : Type u)
    [AddCommGroup N] [Module B N] [Module U N] [IsScalarTower B U N] :
    O ⊗[B] N →+ Z ⊗[U] N := by
  letI : Module O (Z ⊗[U] N) := Module.compHom _ (point L)
  let f := (TensorProduct.mk U Z N 1).toAddMonoidHom
  refine (extend f ?_).toAddMonoidHom
  intro b n
  change (1 : Z) ⊗ₜ[U] (b • n) = (point L (algebraMap B O b)) • ((1 : Z) ⊗ₜ[U] n)
  rw [←IsScalarTower.algebraMap_smul U b n, one_tmul_scale, L.fixed,L.coeff]
  rfl

section
omit [Module D (O ⊗[B] N)] [IsScalarTower O D (O ⊗[B] N)]
theorem disk_tmul (a : O) (x : N) :
    diskLift L N (a ⊗ₜ[B] x) = (point L a) • ((1 : Z) ⊗ₜ[U] x) := rfl

theorem disk_one (x : N) :
    diskLift L N ((1 : O) ⊗ₜ[B] x) = (1 : Z) ⊗ₜ[U] x := by
  rw [disk_tmul,map_one,one_smul]

theorem disk_scale (a : O) (z : O ⊗[B] N) :
    diskLift L N (a • z) = point L a • diskLift L N z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | tmul t x => rw [TensorProduct.smul_tmul',smul_eq_mul,disk_tmul,disk_tmul,map_mul,mul_smul]

end
variable (act : Original L N)
include act in
theorem disk_compatible (d : D) (x : O ⊗[B] N) :
    diskLift L N (d • x) = algebraMap D Z d • diskLift L N x := by
  revert x
  apply L.generated (fun s => ∀ y, diskLift L N (s • y) = algebraMap D Z s • diskLift L N y)
  · intro a y
    rw [IsScalarTower.algebraMap_smul]
    exact disk_scale L a y
  · intro u y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add,map_add,hx,hy]
    | tmul a n =>
      rw [show a ⊗ₜ[B] n = a • ((1 : O) ⊗ₜ[B] n) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        ← IsScalarTower.algebraMap_smul D a, smul_comm (L.σ u),
        IsScalarTower.algebraMap_smul D a, IsScalarTower.algebraMap_smul D a, act, disk_scale, disk_scale, disk_one, disk_one,
        one_tmul_scale, L.fixed, smul_comm (point L a)]
  · intro d e hd he y
    rw [add_smul,map_add,map_add,add_smul,hd,he]
  · intro d e hd he y
    rw [mul_smul,map_mul,mul_smul,hd,he]
end

#print axioms extend
#print axioms disk_compatible
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
