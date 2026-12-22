import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoZeroPure

/-! The length-zero output of the length-two square vanishes on the entire
native iterated tensor/direct-sum block. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Slice (A B : BoundedCoh R) (n : ℕ) (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
    (block k K A n i.1.val i.2 : Type (u+1))

theorem squareTwoZero_all (q : ℤ) :
    (mergeOne k K (q+1)).comp (mergeTwo k K (A:=A) (B:=B) q) = 0 := by
  classical
  let F := (mergeOne k K (q+1)).comp (mergeTwo k K (A:=A) (B:=B) q)
  change F = 0
  apply DirectSum.linearMap_ext (R:=k) (M:=Slice k K A B 1 q)
  intro i
  apply TensorProduct.ext'
  intro x y
  change F (layerIn k K 1 q i (x ⊗ₜ[k] y)) = 0
  let ins : (block k K A 1 i.1.val i.2 : Type (u+1)) →ₗ[k]
      (block k K A 2 B q : Type (u+1)) :=
    (layerIn k K 1 q i).comp (TensorProduct.mk k _ _ x)
  have htail : F.comp ins = 0 := by
    apply DirectSum.linearMap_ext (R:=k) (M:=Slice k K A i.1.val 0 i.2)
    intro j
    apply TensorProduct.ext'
    intro v w
    cases x with
    | up g =>
      cases v with
      | up h =>
        cases w with
        | up f =>
          change mergeOne k K (q+1)
            (mergeTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f))) = 0
          exact squareTwoZero_pure k K q i j g h f
  exact LinearMap.congr_fun htail y

#print axioms squareTwoZero_all

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
