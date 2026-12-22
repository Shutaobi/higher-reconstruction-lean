import HigherReconstruction.DiagonalWalkNativeHochTupleLinear31
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Actual tensor of a composable homogeneous shape. The length-zero
tensor is the ground field, only universe-lifted. Its pure inputs are
the exact original tuples, without coordinates or a finite cutoff. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open CategoryTheory TensorProduct
universe u v w b
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S}
variable {V : Type b} [AddCommGroup V] [Module k V]
variable {x y : S}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 153000

def nativeHochTensor31 (L : Table.{u,max u v,w} k S) (t : NativeHochShape31 S x y) :
    ModuleCat.{max u v} k :=
  NativeHochShape31.rec (motive:=fun _ _ => ModuleCat.{max u v} k)
    (ModuleCat.of k (ULift.{v} k))
    (fun {y z} p _ C => ModuleCat.of k (((L.hom y z).X p) ⊗[k] (C : Type (max u v)))) t

def nativeHochPureTensor31 (t : NativeHochShape31 S x y) :
    nativeHochTuple31 L t → (nativeHochTensor31 L t : Type (max u v)) :=
  NativeHochShape31.rec (motive:=fun _ t => nativeHochTuple31 L t → nativeHochTensor31 L t)
    (fun _ => ULift.up.{v} (1 : k)) (fun _ _ ih a => a.1 ⊗ₜ[k] ih a.2) t

theorem nativeHochTensor_ext31 (t : NativeHochShape31 S x y) :
    ∀ (f g : nativeHochTensor31 L t →ₗ[k] V),
      (∀ a, f (nativeHochPureTensor31 t a)=g (nativeHochPureTensor31 t a)) → f=g := by
  induction t with
  | nil =>
      intro f g h
      apply LinearMap.ext
      intro x
      change ULift.{v} k at x
      have e : x=x.down • ULift.up.{v} (1 : k) := by
        apply ULift.ext
        exact (mul_one _).symm
      rw [e,map_smul,map_smul]
      exact congrArg (x.down • ·) (h PUnit.unit)
  | @cons y z p t ih =>
      intro f g h
      apply TensorProduct.ext'
      intro a b
      let T := TensorProduct.mk k ((L.hom y z).X p) (nativeHochTensor31 L t) a
      have hT : f.comp T=g.comp T := ih _ _ (fun b => h (a,b))
      exact LinearMap.congr_fun hT b

theorem nativeHochTupleLinear_of_tensor31 (t : NativeHochShape31 S x y) :
    ∀ f : nativeHochTensor31 L t →ₗ[k] V,
      NativeHochTupleLinear31 L t (fun a => f (nativeHochPureTensor31 t a)) := by
  induction t with
  | nil => intro f;trivial
  | @cons y z p t ih =>
      intro f
      constructor
      · intro b
        let T := (TensorProduct.mk k ((L.hom y z).X p) (nativeHochTensor31 L t)).flip
          (nativeHochPureTensor31 t b)
        exact ⟨f.comp T,fun a => rfl⟩
      · intro a
        exact ih (f.comp (TensorProduct.mk k ((L.hom y z).X p) (nativeHochTensor31 L t) a))

#print axioms nativeHochTensor_ext31
#print axioms nativeHochTupleLinear_of_tensor31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
