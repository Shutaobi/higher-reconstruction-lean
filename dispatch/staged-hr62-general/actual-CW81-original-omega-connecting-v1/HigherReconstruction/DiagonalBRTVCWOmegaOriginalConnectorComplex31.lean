import HigherReconstruction.DiagonalBRTVSYStalkOmegaKernel
import HigherReconstruction.DiagonalBRTVCWBoundedSourceTensor

/-! The actual R-linear complexes Λ⊗_E X and N in §8. The Ω
module structure is the very native normalized stage-one action,
and the tensor differential is lifted from the exact ordinary A.
These are not inserted into the finite bounded category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
open scoped TensorProduct
open BoundedCoh
open DiagonalTower (Cochain Chain)
open BoundedSourceTensor (sourceD sourceD_sq sourceD_prepend)
open OmegaKernel (Ambient back back_tmul back_inj twisted_image mu)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local instance connectorZeroR31 (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance connectorZeroTower31 (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) = (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def,mul_smul]

local instance connectorOneR31 (M : Coh R) : Module R (stage k M 1) :=
  OmegaKernel.actualModule k R M

def originalConnectorAmbientD31 (A : BoundedCoh R) (i : ℤ) :
    Ambient k R (stage k (A.term i) 0) →ₗ[R] Ambient k R (stage k (A.term (i+1)) 0) :=
  TensorProduct.AlgebraTensorModule.map (R:=k) (A:=R) (LinearMap.id : R →ₗ[R] R) (sourceD k A 0 i)

theorem originalConnectorAmbientD_tmul31 (A : BoundedCoh R) (i : ℤ) (r : R)
    (x : stage k (A.term i) 0) :
    originalConnectorAmbientD31 k A i (r ⊗ₜ[k] x) = r ⊗ₜ[k] sourceD k A 0 i x := rfl

def originalConnectorAmbient31 (A : BoundedCoh R) : Cochain.{u,u} R where
  X i := Ambient k R (stage k (A.term i) 0)
  d := originalConnectorAmbientD31 k A
  dd i x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r x =>
        rw [originalConnectorAmbientD_tmul31,originalConnectorAmbientD_tmul31,sourceD_sq,TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]

private theorem originalConnectorZeroD_smul31 (A : BoundedCoh R) (i : ℤ) (r : R)
    (x : stage k (A.term i) 0) : sourceD k A 0 i (r • x) = r • sourceD k A 0 i x :=
  (A.cochain.d i).map_smul r x

theorem originalConnectorBack_d31 (A : BoundedCoh R) (i : ℤ) (z : stage k (A.term i) 1) :
    originalConnectorAmbientD31 k A i (back k R (stage k (A.term i) 0) z) =
      back k R (stage k (A.term (i+1)) 0) (sourceD k A 1 i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
      obtain ⟨r,rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
      change originalConnectorAmbientD31 k A i (back k R (stage k (A.term i) 0)
        (letter k r ⊗ₜ[k] x)) = back k R (stage k (A.term (i+1)) 0)
          (sourceD k A 1 i (letter k r ⊗ₜ[k] x))
      rw [back_tmul,map_sub,originalConnectorAmbientD_tmul31,originalConnectorAmbientD_tmul31,
        sourceD_prepend,back_tmul,originalConnectorZeroD_smul31]
  | add x y hx hy => simp only [map_add,hx,hy]

def originalConnectorN_D31 (A : BoundedCoh R) (i : ℤ) :
    stage k (A.term i) 1 →ₗ[R] stage k (A.term (i+1)) 1 where
  toFun := sourceD k A 1 i
  map_add' := map_add (sourceD k A 1 i)
  map_smul' r x := by
    change sourceD k A 1 i (r • x) = r • sourceD k A 1 i x
    apply back_inj k R (stage k (A.term (i+1)) 0)
    calc
      back k R (stage k (A.term (i+1)) 0) (sourceD k A 1 i (r • x)) =
          originalConnectorAmbientD31 k A i (back k R (stage k (A.term i) 0) (r • x)) :=
        (originalConnectorBack_d31 k A i _).symm
      _ = originalConnectorAmbientD31 k A i (r • back k R (stage k (A.term i) 0) x) :=
        congrArg (originalConnectorAmbientD31 k A i) (twisted_image k R (stage k (A.term i) 0) r x)
      _ = r • originalConnectorAmbientD31 k A i (back k R (stage k (A.term i) 0) x) :=
        map_smul (originalConnectorAmbientD31 k A i) _ _
      _ = r • back k R (stage k (A.term (i+1)) 0) (sourceD k A 1 i x) := by
        rw [originalConnectorBack_d31]
      _ = back k R (stage k (A.term (i+1)) 0) (r • sourceD k A 1 i x) :=
        (twisted_image k R (stage k (A.term (i+1)) 0) r (sourceD k A 1 i x)).symm

def originalConnectorN31 (A : BoundedCoh R) : Cochain.{u,u} R where
  X i := stage k (A.term i) 1
  d := originalConnectorN_D31 k A
  dd i x := sourceD_sq k A 1 i x

def originalConnectorInclusion31 (A : BoundedCoh R) :
    Chain (originalConnectorN31 k A) (originalConnectorAmbient31 k A) where
  app i := {
    toFun := back k R (stage k (A.term i) 0)
    map_add' := map_add (back k R (stage k (A.term i) 0))
    map_smul' := twisted_image k R (stage k (A.term i) 0) }
  comm i x := originalConnectorBack_d31 k A i x

def originalConnectorMu31 (A : BoundedCoh R) :
    Chain (originalConnectorAmbient31 k A) A.cochain where
  app i := mu k R (stage k (A.term i) 0)
  comm i x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r x =>
        change A.cochain.d i (r • (show A.cochain.X i from x)) =
          r • A.cochain.d i (show A.cochain.X i from x)
        exact (A.cochain.d i).map_smul r x
    | add x y hx hy => simp only [map_add,hx,hy]

theorem originalConnector_mu_back_zero31 (A : BoundedCoh R) (i : ℤ)
    (z : (originalConnectorN31 k A).X i) :
    (originalConnectorMu31 k A).app i ((originalConnectorInclusion31 k A).app i z) = 0 := by
  have h := (OmegaKernel.encode k R (stage k (A.term i) 0) z).property
  exact LinearMap.mem_ker.mp ((Submodule.restrictScalars_mem k _ _).mp h)

#print axioms originalConnectorBack_d31
#print axioms originalConnectorN31
#print axioms originalConnectorMu31
#print axioms originalConnector_mu_back_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
end
