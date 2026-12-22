import HigherReconstruction.D5GeoPreprojectiveInput
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The canonical free presentation used to read the mixed derivation quotient
as Ext¹, with actual action augmentation B⊗_F S→S. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
open scoped TensorProduct
open TensorProduct LinearMap
universe u
variable {F B S T : Type u} [Field F] [Ring B] [Algebra F B]
  [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
  [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T]

def augment : (B ⊗[F] S) →ₗ[B] S :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (S →ₗ[F] S) LinearMap.id)

@[simp] theorem augment_pure (b : B) (x : S) :
    augment (F:=F) (b ⊗ₜ[F] x) = b • x := rfl

theorem augment_onto : Function.Surjective (augment (F:=F) (B:=B) (S:=S)) :=
  fun x => ⟨1 ⊗ₜ[F] x,one_smul B x⟩

abbrev Relations := LinearMap.ker (augment (F:=F) (B:=B) (S:=S))

def splitUnit : S →ₗ[F] (B ⊗[F] S) := TensorProduct.mk F B S 1

def retractRel : (B ⊗[F] S) →ₗ[F] Relations (F:=F) (B:=B) (S:=S) := by
  let m : (B ⊗[F] S) →ₗ[F] (B ⊗[F] S) :=
    LinearMap.id - splitUnit.comp ((augment (F:=F) (B:=B) (S:=S)).restrictScalars F)
  refine m.codRestrict ((LinearMap.ker (augment (F:=F) (B:=B) (S:=S))).restrictScalars F) ?_
  intro z
  change augment (F:=F) (z - (1:B) ⊗ₜ[F] augment z) = 0
  rw [map_sub,augment_pure,one_smul,sub_self]

def letter (b : B) (x : S) : Relations (F:=F) (B:=B) (S:=S) :=
  retractRel (b ⊗ₜ[F] x)

theorem letter_val (b : B) (x : S) :
    (letter (F:=F) b x).val = b ⊗ₜ[F] x - 1 ⊗ₜ[F] (b • x) := rfl

theorem letter_mul (a b : B) (x : S) :
    letter (F:=F) (a*b) x = a • letter (F:=F) b x + letter (F:=F) a (b • x) := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, letter_val, smul_sub]
  change _ = ((a*b) ⊗ₜ[F] x - (a*1) ⊗ₜ[F] (b • x)) +
    (a ⊗ₜ[F] (b • x) - 1 ⊗ₜ[F] (a • b • x))
  rw [mul_one,mul_smul]
  abel

theorem retractRes (z : Relations (F:=F) (B:=B) (S:=S)) :
    retractRel z.val = z := by
  apply Subtype.ext
  change z.val - (1:B) ⊗ₜ[F] augment z.val = z.val
  rw [show augment z.val = 0 from z.property,tmul_zero,sub_zero]

def readDerivation (d : mixedZ F B S T) : (B ⊗[F] S) →ₗ[F] T :=
  TensorProduct.lift d.val

theorem read_smul (d : mixedZ F B S T) (a : B) (z : B ⊗[F] S) :
    readDerivation d (a • z) = a • readDerivation d z + d.val a (augment z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add,map_add,hx,hy,map_add,map_add,map_add,smul_add]
    abel
  | tmul b x =>
    change d.val (a*b) x = a • d.val b x + d.val a (b • x)
    exact d.property a b x

def readRel (d : mixedZ F B S T) : Relations (F:=F) (B:=B) (S:=S) →ₗ[B] T where
  toFun z := readDerivation d z.val
  map_add' x y := map_add _ _ _
  map_smul' a z := by
    change readDerivation d (a • z.val) = a • readDerivation d z.val
    rw [read_smul, show augment z.val = 0 from z.property,map_zero,add_zero]

private theorem d_one (d : mixedZ F B S T) (x : S) : d.val 1 x = 0 := by
  have h := d.property 1 1 x
  rw [mul_one,one_smul,one_smul] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

theorem read_letter (d : mixedZ F B S T) (a : B) (x : S) :
    readRel d (letter (F:=F) a x) = d.val a x := by
  change readDerivation d ((letter (F:=F) a x).val) = _
  rw [letter_val,map_sub]
  change d.val a x - d.val 1 (a • x) = _
  rw [d_one,sub_zero]

#print axioms augment
#print axioms letter_mul
#print axioms read_letter
end HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
