import HigherReconstruction.HR67VdBOriginalIndexedPairMatchingEquiv
import HigherReconstruction.HR67VdBOriginalPullScalar

/-! Install the two exterior actions on the exact same original
balanced pair. The additive equivalence is the existing matching
read; only the scalar on its coefficient array is changed. These
are independent of the pair's middle action and of the splice. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  {q : GradedQuiver I J} {n m : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n) (D : VdBLeftIndexedLayer (k:=k) q m)

local notation "M" => VdBOriginalLengthJunction q n m
local notation "Q" => A.carrier ⊗[I → k] D.carrier
local notation "ML" => matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m)

def vdBOriginalIndexedPairExteriorModule (label : M → I) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    Module (I → k) Q := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) (M → k) := endpointModule (k:=k) ML
  let E : Q ≃+ (M → k) := (vdBOriginalIndexedPairMatchingEquiv A D).toAddEquiv
  letI : Module (I → k) (M → k) := endpointModule (k:=k) label
  exact vdBOriginalPullScalar E

abbrev vdBOriginalIndexedPairLeftModule :=
  vdBOriginalIndexedPairExteriorModule A D (fun p : M => originalWordStart q n p.val.1)

abbrev vdBOriginalIndexedPairRightModule :=
  vdBOriginalIndexedPairExteriorModule A D (fun p : M => originalWordFinish q m p.val.2)

def vdBOriginalIndexedPairExteriorEquiv (label : M → I) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) Q := vdBOriginalIndexedPairExteriorModule A D label
    letI : Module (I → k) (M → k) := endpointModule (k:=k) label
    Q ≃ₗ[I → k] (M → k) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) (M → k) := endpointModule (k:=k) ML
  let E : Q ≃+ (M → k) := (vdBOriginalIndexedPairMatchingEquiv A D).toAddEquiv
  letI : Module (I → k) (M → k) := endpointModule (k:=k) label
  exact vdBOriginalPullScalarLinearEquiv E

theorem vdBOriginalIndexedPairExteriorEquiv_toAddEquiv (label : M → I) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) (M → k) := endpointModule (k:=k) ML
    let E : Q ≃+ (M → k) := (vdBOriginalIndexedPairMatchingEquiv A D).toAddEquiv
    letI : Module (I → k) Q := vdBOriginalIndexedPairExteriorModule A D label
    letI : Module (I → k) (M → k) := endpointModule (k:=k) label
    (vdBOriginalIndexedPairExteriorEquiv A D label).toAddEquiv = E :=
  rfl

/-- Select the exterior scalar from the supplied module dictionary itself.
The tensor type also has a default middle SMul, which is not this action. -/
def vdBOriginalIndexedPairExteriorAct (label : M → I) (s : I → k) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    Q → Q := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  let S : SMul (I → k) Q :=
    (vdBOriginalIndexedPairExteriorModule A D label).toDistribMulAction.toDistribSMul.toSMul
  exact fun w => @SMul.smul (I → k) Q S s w

theorem vdBOriginalIndexedPairExterior_smul_read (label : M → I) (s : I → k) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) (M → k) := endpointModule (k:=k) ML
    let E : Q ≃+ (M → k) := (vdBOriginalIndexedPairMatchingEquiv A D).toAddEquiv
    ∀ (w : Q) (p : M), E (vdBOriginalIndexedPairExteriorAct A D label s w) p = s (label p) * E w p := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) (M → k) := endpointModule (k:=k) ML
  let E : Q ≃+ (M → k) := (vdBOriginalIndexedPairMatchingEquiv A D).toAddEquiv
  letI : Module (I → k) (M → k) := endpointModule (k:=k) label
  change ∀ (w : Q) (p : M), E (vdBOriginalIndexedPairExteriorAct A D label s w) p = s (label p) * E w p
  intro w p
  calc
    _ = (s • E w) p := congrFun (vdBOriginalPullScalar_read E s w) p
    _ = _ := endpoint_smul_apply label s (E w) p

#print axioms vdBOriginalIndexedPairLeftModule
#print axioms vdBOriginalIndexedPairRightModule
#print axioms vdBOriginalIndexedPairExteriorEquiv_toAddEquiv
#print axioms vdBOriginalIndexedPairExteriorAct
#print axioms vdBOriginalIndexedPairExterior_smul_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
