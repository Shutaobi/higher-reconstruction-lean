import HigherReconstruction.DiagonalWalkNativeHochTensor31

/-! Universal descent for one actual composable tuple shape. The proof
is recursive only in this one finite shape; no bound is imposed on
the entire cochain family. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open CategoryTheory TensorProduct
universe u v w b
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S}
variable {V : Type b} [AddCommGroup V] [Module k V]
variable {x y : S}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 157000

theorem nativeHochTensor_exists31 (t : NativeHochShape31 S x y) :
    ∀ f : nativeHochTuple31 L t → V, NativeHochTupleLinear31 L t f →
      ∃ M : nativeHochTensor31 L t →ₗ[k] V,
        ∀ a, M (nativeHochPureTensor31 t a)=f a := by
  induction t with
  | nil =>
      intro f _
      let M : ULift.{v} k →ₗ[k] V :=
        { toFun := fun a => a.down • f PUnit.unit
          map_add' := fun a b => add_smul a.down b.down (f PUnit.unit)
          map_smul' := fun c a => mul_smul c a.down (f PUnit.unit) }
      refine ⟨M,?_⟩
      intro a
      cases a
      exact one_smul k (f PUnit.unit)
  | @cons y z p t ih =>
      intro f hf
      have H (a : (L.hom y z).X p) :
          ∃ M : nativeHochTensor31 L t →ₗ[k] V,
            ∀ b, M (nativeHochPureTensor31 t b)=f (a,b) :=
        ih (fun b => f (a,b)) (hf.2 a)
      let G := fun a : (L.hom y z).X p => Classical.choose (H a)
      have hG (a : (L.hom y z).X p) (b : nativeHochTuple31 L t) :
          G a (nativeHochPureTensor31 t b)=f (a,b) := Classical.choose_spec (H a) b
      let B : (L.hom y z).X p →ₗ[k] (nativeHochTensor31 L t →ₗ[k] V) :=
        { toFun := G
          map_add' := fun a b => by
            apply nativeHochTensor_ext31 t
            intro c
            obtain ⟨M,hM⟩ := hf.1 c
            change G (a+b) (nativeHochPureTensor31 t c)=
              G a (nativeHochPureTensor31 t c)+G b (nativeHochPureTensor31 t c)
            rw [hG,hG,hG,hM,hM,hM,map_add]
          map_smul' := fun e a => by
            apply nativeHochTensor_ext31 t
            intro b
            obtain ⟨M,hM⟩ := hf.1 b
            change G (e • a) (nativeHochPureTensor31 t b)=e • G a (nativeHochPureTensor31 t b)
            rw [hG,hG,hM,hM,map_smul] }
      refine ⟨TensorProduct.lift B,?_⟩
      intro a
      change (TensorProduct.lift B) (a.1 ⊗ₜ[k] nativeHochPureTensor31 t a.2)=f a
      rw [TensorProduct.lift.tmul]
      exact hG a.1 a.2

def nativeHochTensor_desc31 (t : NativeHochShape31 S x y)
    (f : nativeHochTuple31 L t → V) (hf : NativeHochTupleLinear31 L t f) :
    nativeHochTensor31 L t →ₗ[k] V := Classical.choose (nativeHochTensor_exists31 t f hf)

theorem nativeHochTensor_desc_read31 (t : NativeHochShape31 S x y)
    (f : nativeHochTuple31 L t → V) (hf : NativeHochTupleLinear31 L t f)
    (a : nativeHochTuple31 L t) :
    nativeHochTensor_desc31 t f hf (nativeHochPureTensor31 t a)=f a :=
  Classical.choose_spec (nativeHochTensor_exists31 t f hf) a

#print axioms nativeHochTensor_exists31
#print axioms nativeHochTensor_desc_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
