import HigherReconstruction.GZLiteralFiniteCut
import HigherReconstruction.HR67VdBOriginalLengthCutAt
import HigherReconstruction.HR67VdBIndexedLayerSpliceScalars
import HigherReconstruction.HR67GZVertexBalancedRebuild
import HigherReconstruction.HR67GZVertexBalancedSurjective

/-! The actual balanced tensor of two arbitrary original indexed layers
is linearly equivalent to its matching coefficients at the original
junction. This is the existing matching read on the exact first right
and second stored left modules, not the first-letter successor. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {I J : Type u} [Fintype I] [Fintype J]

private theorem vdBOriginalPairLength_finite (q : GradedQuiver I J) (a : ℕ) :
    Finite (OriginalLengthWord q a) := by
  letI : Finite (Literal.Short q a) := Literal.finite_short q a
  let f : OriginalLengthWord q a → Literal.Short q a := fun p => ⟨p.val, le_of_eq p.property⟩
  apply Finite.of_injective f
  intro p p' h
  exact Subtype.ext (congrArg (fun w : Literal.Short q a => w.val) h)

variable {k : Type u} [Field k] {q : GradedQuiver I J} {n m : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n) (D : VdBLeftIndexedLayer (k:=k) q m)

local notation "Wn" => OriginalLengthWord q n
local notation "Wm" => OriginalLengthWord q m
local notation "M" => VdBOriginalLengthJunction q n m
local notation "fn" => originalWordFinish q n
local notation "sm" => originalWordStart q m
local notation "mLabel" => matchingEndpointLabel fn sm

def vdBOriginalIndexedPairMatchingEquiv :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) (M → k) := endpointModule (k:=k) mLabel
    (A.carrier ⊗[I → k] D.carrier) ≃ₗ[I → k] (M → k) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) (Wn → k) := endpointModule (k:=k) fn
  letI : Module (I → k) (Wm → k) := endpointModule (k:=k) sm
  letI : Module (I → k) (M → k) := endpointModule (k:=k) mLabel
  letI : Finite Wn := vdBOriginalPairLength_finite q n
  letI : Finite Wm := vdBOriginalPairLength_finite q m
  letI : Fintype Wn := Fintype.ofFinite Wn
  letI : Fintype Wm := Fintype.ofFinite Wm
  let eA : A.carrier ≃ₗ[I → k] (Wn → k) := vdBIndexedLayerCoordEquiv A fn
  let eD : D.carrier ≃ₗ[I → k] (Wm → k) := D.coords
  let E : ((Wn → k) ⊗[I → k] (Wm → k)) →ₗ[I → k] (M → k) :=
    matchingEndpointTensorRead (k:=k) fn sm
  have hE : Function.Bijective E :=
    ⟨matchingEndpointTensorRead_injective (k:=k) fn sm,
      matchingEndpointTensorRead_surjective (k:=k) fn sm⟩
  exact (TensorProduct.congr eA eD).trans (LinearEquiv.ofBijective E hE)

theorem vdBOriginalIndexedPairMatchingEquiv_toLinearMap :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) (Wn → k) := endpointModule (k:=k) fn
    letI : Module (I → k) (Wm → k) := endpointModule (k:=k) sm
    letI : Module (I → k) (M → k) := endpointModule (k:=k) mLabel
    (vdBOriginalIndexedPairMatchingEquiv A D).toLinearMap =
      (matchingEndpointTensorRead (k:=k) fn sm).comp
        (TensorProduct.map (vdBIndexedLayerCoordEquiv A fn).toLinearMap D.coords.toLinearMap) :=
  rfl

#print axioms vdBOriginalIndexedPairMatchingEquiv
#print axioms vdBOriginalIndexedPairMatchingEquiv_toLinearMap
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
