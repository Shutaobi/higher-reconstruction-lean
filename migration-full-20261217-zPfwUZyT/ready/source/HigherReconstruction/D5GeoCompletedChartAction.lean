import Mathlib.RingTheory.TensorProduct.Basic

/-! Extend the given action, not an independently supplied action of the
new coordinate ring on the disk. No flatness hypothesis on N. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u
variable {B : Type u} [CommRing B] (O U N : Type u) [CommRing O] [CommRing U]
    [Algebra B O] [Algebra B U] [AddCommGroup N] [Module B N] [Module U N]
    [IsScalarTower B U N]

def endChange : Module.End B N →ₐ[B] Module.End O (O ⊗[B] N) where
  toFun := LinearMap.baseChange O
  map_zero' := LinearMap.baseChange_zero
  map_add' := LinearMap.baseChange_add
  map_one' := LinearMap.baseChange_id
  map_mul' f g := LinearMap.baseChange_comp g f
  commutes' b := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a n =>
      change (LinearMap.baseChange O (algebraMap B (Module.End B N) b)) (a ⊗ₜ[B] n) =
        b • (a ⊗ₜ[B] n)
      rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul',TensorProduct.smul_tmul]
      rfl

def sectionAction : O ⊗[B] U →ₐ[O] Module.End O (O ⊗[B] N) :=
  Algebra.TensorProduct.lift (Algebra.ofId O _)
    ((endChange (B:=B) O N).comp (Algebra.lsmul B B N)) (fun a _ => Algebra.commutes a _)

theorem sectionAction_tmul (a b : O) (v : U) (n : N) :
    sectionAction (B:=B) O U N (a ⊗ₜ[B] v) (b ⊗ₜ[B] n) = (a*b) ⊗ₜ[B] (v • n) := by
  rw [sectionAction,Algebra.TensorProduct.lift_tmul,Module.End.mul_apply]
  change a • ((LinearMap.baseChange O (Algebra.lsmul B B N v)) (b ⊗ₜ[B] n)) = _
  rw [LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  rfl

theorem sectionAction_ker (v : U) (h : ∀ n : N, v • n = 0) :
    sectionAction (B:=B) O U N ((1:O) ⊗ₜ[B] v) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b n => rw [sectionAction_tmul,h,TensorProduct.tmul_zero,LinearMap.zero_apply]

#print axioms sectionAction
#print axioms sectionAction_tmul
#print axioms sectionAction_ker
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
