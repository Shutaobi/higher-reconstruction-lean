import HigherReconstruction.HR67VdBOriginalIndexedTripleMatchingEquiv
import HigherReconstruction.HR67VdBOriginalTripleCoordinateAssoc

/-! The additive associator on the two actual nested balanced
tensors. It is defined by the original coefficient reads and
the original three-factor reindex, independently of the splice. -/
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

/-- The already existing left-associated domain, with its right
exterior module on the inner A,D tensor. -/
abbrev VdBOriginalIndexedTripleLeftTensor :=
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) E.carrier := E.left
  let Q := A.carrier ⊗[I → k] D.carrier
  letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
  Q ⊗[I → k] E.carrier

/-- The already existing right-associated domain, with its left
exterior module on the inner D,E tensor. -/
abbrev VdBOriginalIndexedTripleRightTensor :=
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.right
  letI : Module (I → k) E.carrier := E.left
  let Q := D.carrier ⊗[I → k] E.carrier
  letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule D E
  A.carrier ⊗[I → k] Q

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

def vdBOriginalIndexedTripleAssociator : LT ≃+ RT := by
  letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
  let L : LT ≃+ (JL → k) := (vdBOriginalIndexedTripleLeftMatchingEquiv A D E).toAddEquiv
  letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
  let R : RT ≃+ (JR → k) := (vdBOriginalIndexedTripleRightMatchingEquiv A D E).toAddEquiv
  exact L.trans ((vdBOriginalTripleCoordinateAssoc (k:=k) q n m r).trans R.symm)

theorem vdBOriginalIndexedTripleAssociator_read (x : LT) (p : JR) :
    vdBOriginalIndexedTripleRightMatchingEquiv A D E
        (vdBOriginalIndexedTripleAssociator A D E x) p =
      vdBOriginalIndexedTripleLeftMatchingEquiv A D E x
        ((vdBOriginalTripleJunctionAssoc q n m r).symm p) := by
  letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
  let L : LT ≃+ (JL → k) := (vdBOriginalIndexedTripleLeftMatchingEquiv A D E).toAddEquiv
  letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
  let R : RT ≃+ (JR → k) := (vdBOriginalIndexedTripleRightMatchingEquiv A D E).toAddEquiv
  let T := vdBOriginalTripleCoordinateAssoc (k:=k) q n m r
  change R (R.symm (T (L x))) p = T (L x) p
  exact congrFun (R.apply_symm_apply (T (L x))) p

#print axioms vdBOriginalIndexedTripleAssociator
#print axioms vdBOriginalIndexedTripleAssociator_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
