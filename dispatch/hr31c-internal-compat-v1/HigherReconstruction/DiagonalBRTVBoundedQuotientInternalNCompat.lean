import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem internalN_one (q : ℤ) :
    internalN k K A 1 B q = internalOne k K (A:=A) (B:=B) q := by
  classical
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A 0 i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x y
  cases x with
  | up g =>
    cases y with
    | up f =>
      let z := layerIn k K (A:=A) (B:=B) 0 q i (ULift.up g ⊗ₜ[k] ULift.up f)
      change internalSucc k K (A:=A) (B:=B) 0 (internalN k K A 0) q z = internalOne k K q z
      have h := internalSucc_read k K (A:=A) (B:=B) 0 (internalN k K A 0) q i g (ULift.up f)
      have hv : internalN k K A 0 i.1.val i.2 (ULift.up f) = ULift.up (delta i.2 f) := rfl
      rw [hv] at h
      exact h.trans (internalOne_pure k K (A:=A) (B:=B) q i g f).symm

theorem internalN_two (q : ℤ) :
    internalN k K A 2 B q = internalTwo k K (A:=A) (B:=B) q := by
  classical
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A 1 i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x v
  cases x with
  | up g =>
    let z := layerIn k K (A:=A) (B:=B) 1 q i (ULift.up g ⊗ₜ[k] v)
    change internalSucc k K (A:=A) (B:=B) 1 (internalN k K A 1) q z = internalTwo k K q z
    have h := internalSucc_read k K (A:=A) (B:=B) 1 (internalN k K A 1) q i g v
    have hv : internalN k K A 1 i.1.val i.2 v = internalOne k K (A:=A) (B:=i.1.val) i.2 v :=
      LinearMap.congr_fun (internalN_one k K (A:=A) (B:=i.1.val) i.2) v
    rw [hv] at h
    exact h.trans (internalTwo_read k K (A:=A) (B:=B) q i g v).symm
#print axioms internalN_one
#print axioms internalN_two
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
