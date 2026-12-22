import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare
import HigherReconstruction.DiagonalAlgebraicTensor

/-! The head contribution g ε_X has suspended degree |g|-1. Its
length-preserving differential is still native d(g), with no extra
sign on that first factor. These maps take the standard tensor of
that actual head with the actual tail to the literal word block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open DiagonalTower (Cochain)
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

def nativeInternalBlockCochain31 (A : BoundedCoh R) (n : ℕ) (B : BoundedCoh R) :
    Cochain.{u,u+1} k where
  X := fun q => (block k K A n B q : Type (u+1))
  d := internalN k K A n B
  dd q x := LinearMap.congr_fun (internalN_square k K A n B q) x

def nativeHeadSuspensionInternal31 (X B : BoundedCoh R) : Cochain.{u,u+1} k where
  X := fun p => (block k K X 0 B (p+1) : Type (u+1))
  d p := internalN k K X 0 B (p+1)
  dd p x := LinearMap.congr_fun (internalN_square k K X 0 B (p+1)) x

theorem nativeHeadSuspensionInternal_d31 {X B : BoundedCoh R} (p : ℤ)
    (g : Homogeneous X B (p+1)) :
    (nativeHeadSuspensionInternal31 k K X B).d p (ULift.up g) =
      ULift.up (delta (p+1) g) := rfl

theorem nativeHeadTotalDegree31 {q : ℤ} (i : DiagonalTensor.Place q) :
    i.p+1 = q+1-i.q := by have he := i.sum; omega

def nativeHeadBlockShift31 {X B : BoundedCoh R} {r s : ℤ} (e : r=s) :
    (block k K X 0 B r : Type (u+1)) →ₗ[k] (block k K X 0 B s : Type (u+1)) := by
  subst s
  exact LinearMap.id

theorem nativeHeadBlockShift_up31 {X B : BoundedCoh R} {r s : ℤ} (e : r=s)
    (g : Homogeneous X B r) :
    nativeHeadBlockShift31 k K e (ULift.up g) = ULift.up (regrade e g) := by
  subst s
  rfl

def nativeHeadTotalIn31 (A B : BoundedCoh R) (n : ℕ) (X : {X : BoundedCoh R // K X}) (q : ℤ) :
    DiagonalTensor.space (nativeHeadSuspensionInternal31 k K X.val B)
      (nativeInternalBlockCochain31 k K A n X.val) q →ₗ[k]
      (block k K A (n+1) B q : Type (u+1)) :=
  DiagonalTensor.lift (nativeHeadSuspensionInternal31 k K X.val B)
    (nativeInternalBlockCochain31 k K A n X.val)
    (fun i => ((TensorProduct.mk k _ _).compr₂ (layerIn k K (A:=A) (B:=B) n q (X,i.q))).comp
      (nativeHeadBlockShift31 k K (X:=X.val) (B:=B) (nativeHeadTotalDegree31 i)))

theorem nativeHeadTotalIn_pure31 (A B : BoundedCoh R) (n : ℕ) (X : {X : BoundedCoh R // K X})
    {q : ℤ} (i : DiagonalTensor.Place q) (g : Homogeneous X.val B (i.p+1))
    (w : (block k K A n X.val i.q : Type (u+1))) :
    nativeHeadTotalIn31 k K A B n X q
      (DiagonalTensor.pure (nativeHeadSuspensionInternal31 k K X.val B)
        (nativeInternalBlockCochain31 k K A n X.val) i (ULift.up g) w) =
      layerIn k K (A:=A) (B:=B) n q (X,i.q)
        (ULift.up (regrade (nativeHeadTotalDegree31 i) g) ⊗ₜ[k] w) := by
  rw [nativeHeadTotalIn31,DiagonalTensor.lift_pure]
  change layerIn k K (A:=A) (B:=B) n q (X,i.q)
      (nativeHeadBlockShift31 k K (nativeHeadTotalDegree31 i) (ULift.up g) ⊗ₜ[k] w) = _
  rw [nativeHeadBlockShift_up31]

#print axioms nativeInternalBlockCochain31
#print axioms nativeHeadSuspensionInternal_d31
#print axioms nativeHeadTotalIn_pure31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
