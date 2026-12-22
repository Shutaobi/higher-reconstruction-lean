import HigherReconstruction.HR67VdBOriginalIndexedTripleAssociator
import HigherReconstruction.HR67VdBOriginalIndexedTripleLeftMatchingPure
import HigherReconstruction.HR67VdBOriginalIndexedTripleRightMatchingPure

/-! The original-coordinate associator sends the actual left nested
pure tensor to the actual right nested pure tensor. The only scalar
rearrangement is associativity in the coefficient field, in the same
order of the three original words. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  {q : GradedQuiver I J} {n m r : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)
  (D : VdBLeftIndexedLayer (k:=k) q m)
  (E : VdBLeftIndexedLayer (k:=k) q r)

local notation "LT" => VdBOriginalIndexedTripleLeftTensor A D E
local notation "RT" => VdBOriginalIndexedTripleRightTensor A D E
local notation "JL" => VdBOriginalTripleJunctionLeft q n m r
local notation "JR" => VdBOriginalTripleJunctionRight q n m r

local notation "FAD" =>
  (fun p : VdBOriginalLengthJunction q n m => originalWordFinish q m (Prod.snd (Subtype.val p)))
local notation "SDE" =>
  (fun p : VdBOriginalLengthJunction q m r => originalWordStart q m (Prod.fst (Subtype.val p)))
local notation "ML" => matchingEndpointLabel FAD (originalWordStart q r)
local notation "MR" => matchingEndpointLabel (originalWordFinish q n) SDE

def vdBOriginalIndexedTripleLeftPure (x : A.carrier) (y : D.carrier) (z : E.carrier) : LT := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) E.carrier := E.left
  let Q := A.carrier ⊗[I → k] D.carrier
  let t : Q := x ⊗ₜ[I → k] y
  letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
  exact (show Q ⊗[I → k] E.carrier from t ⊗ₜ[I → k] z)

def vdBOriginalIndexedTripleRightPure (x : A.carrier) (y : D.carrier) (z : E.carrier) : RT := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.right
  letI : Module (I → k) E.carrier := E.left
  let Q := D.carrier ⊗[I → k] E.carrier
  let t : Q := y ⊗ₜ[I → k] z
  letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule D E
  exact (show A.carrier ⊗[I → k] Q from x ⊗ₜ[I → k] t)

theorem vdBOriginalIndexedTripleAssociator_tmul (x : A.carrier) (y : D.carrier) (z : E.carrier) :
    vdBOriginalIndexedTripleAssociator A D E
        (vdBOriginalIndexedTripleLeftPure A D E x y z) =
      vdBOriginalIndexedTripleRightPure A D E x y z := by
  letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
  let L : LT ≃+ (JL → k) := (vdBOriginalIndexedTripleLeftMatchingEquiv A D E).toAddEquiv
  letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
  let R : RT ≃+ (JR → k) := (vdBOriginalIndexedTripleRightMatchingEquiv A D E).toAddEquiv
  let u := vdBOriginalIndexedTripleLeftPure A D E x y z
  let v := vdBOriginalIndexedTripleRightPure A D E x y z
  change vdBOriginalIndexedTripleAssociator A D E u = v
  apply R.injective
  funext p
  let t := (vdBOriginalTripleJunctionAssoc q n m r).symm p
  calc
    _ = L u t := vdBOriginalIndexedTripleAssociator_read A D E u p
    _ = (A.read x t.val.1.val.1 * D.read y t.val.1.val.2) * E.read z t.val.2 :=
      vdBOriginalIndexedTripleLeftMatchingEquiv_nested_tmul A D E x y z t
    _ = (A.read x p.val.1 * D.read y p.val.2.val.1) * E.read z p.val.2.val.2 := rfl
    _ = A.read x p.val.1 * (D.read y p.val.2.val.1 * E.read z p.val.2.val.2) := mul_assoc _ _ _
    _ = _ := (vdBOriginalIndexedTripleRightMatchingEquiv_nested_tmul A D E x y z p).symm

#print axioms vdBOriginalIndexedTripleAssociator_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
