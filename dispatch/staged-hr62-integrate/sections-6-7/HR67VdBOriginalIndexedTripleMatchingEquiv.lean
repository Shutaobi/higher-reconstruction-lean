import HigherReconstruction.GZLiteralFiniteCut
import HigherReconstruction.HR67GZVertexBalancedRebuild
import HigherReconstruction.HR67GZVertexBalancedSurjective
import HigherReconstruction.HR67VdBOriginalIndexedPairExterior
import HigherReconstruction.HR67VdBOriginalTripleCoordinateAssoc

/-! The two actual nested balanced tensors read onto the original
nested matching arrays. The inner tensor uses its pulled-back
exterior module, not its default middle module. No product on the
layers or identification of the two tensor domains is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u

section Matching
variable {k I U W X Y : Type u} [Field k] [Fintype U] [Fintype W]
  [AddCommGroup X] [Module (I → k) X] [AddCommGroup Y] [Module (I → k) Y]
  (l : U → I) (r : W → I)
  (f : letI := endpointModule (k:=k) l; X ≃ₗ[I → k] (U → k))
  (g : letI := endpointModule (k:=k) r; Y ≃ₗ[I → k] (W → k))

private def vdBReadOuterMatchingEquiv :
    letI := endpointModule (k:=k) (matchingEndpointLabel l r)
    (X ⊗[I → k] Y) ≃ₗ[I → k] (MatchingEndpointPair l r → k) := by
  letI : Module (I → k) (U → k) := endpointModule (k:=k) l
  letI : Module (I → k) (W → k) := endpointModule (k:=k) r
  letI : Module (I → k) (MatchingEndpointPair l r → k) :=
    endpointModule (k:=k) (matchingEndpointLabel l r)
  let e := matchingEndpointTensorRead (k:=k) l r
  have he : Function.Bijective e :=
    ⟨matchingEndpointTensorRead_injective (k:=k) l r,
      matchingEndpointTensorRead_surjective (k:=k) l r⟩
  exact (TensorProduct.congr f g).trans (LinearEquiv.ofBijective e he)

end Matching

variable {I J : Type u} [Fintype I] [Fintype J] (q : GradedQuiver I J)

private def vdBTripleWordFintype (a : ℕ) : Fintype (OriginalLengthWord q a) := by
  letI : Finite (Literal.Short q a) := Literal.finite_short q a
  let f : OriginalLengthWord q a → Literal.Short q a := fun p => ⟨p.val, le_of_eq p.property⟩
  have hf : Function.Injective f :=
    fun p p' h => Subtype.ext (congrArg (fun w : Literal.Short q a => w.val) h)
  letI : Finite (OriginalLengthWord q a) := Finite.of_injective f hf
  exact Fintype.ofFinite _

variable {k : Type u} [Field k] {q} {n m r : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)
  (D : VdBLeftIndexedLayer (k:=k) q m)
  (E : VdBLeftIndexedLayer (k:=k) q r)

local notation "QAD" => A.carrier ⊗[I → k] D.carrier
local notation "QDE" => D.carrier ⊗[I → k] E.carrier
local notation "MAD" => VdBOriginalLengthJunction q n m
local notation "MDE" => VdBOriginalLengthJunction q m r
local notation "JL" => VdBOriginalTripleJunctionLeft q n m r
local notation "JR" => VdBOriginalTripleJunctionRight q n m r
local notation "FAD" => (fun p : MAD => originalWordFinish q m (Prod.snd (Subtype.val p)))
local notation "SDE" => (fun p : MDE => originalWordStart q m (Prod.fst (Subtype.val p)))
local notation "ML" => matchingEndpointLabel FAD (originalWordStart q r)
local notation "MR" => matchingEndpointLabel (originalWordFinish q n) SDE

/-- The actual left-associated tensor, with the terminal label on its
inner pair for the second balancing. -/
def vdBOriginalIndexedTripleLeftMatchingEquiv :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup E.carrier := E.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) E.carrier := E.left
    letI : Module (I → k) QAD := vdBOriginalIndexedPairRightModule A D
    letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
    (QAD ⊗[I → k] E.carrier) ≃ₗ[I → k] (JL → k) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) E.carrier := E.left
  letI : Module (I → k) QAD := vdBOriginalIndexedPairRightModule A D
  letI : Module (I → k) (MAD → k) := endpointModule (k:=k) FAD
  letI : Module (I → k) (OriginalLengthWord q r → k) :=
    endpointModule (k:=k) (originalWordStart q r)
  letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
  letI : Fintype (OriginalLengthWord q n) := vdBTripleWordFintype q n
  letI : Fintype (OriginalLengthWord q m) := vdBTripleWordFintype q m
  letI : Fintype (OriginalLengthWord q r) := vdBTripleWordFintype q r
  letI : Fintype MAD := Fintype.ofFinite MAD
  let f : QAD ≃ₗ[I → k] (MAD → k) := vdBOriginalIndexedPairExteriorEquiv A D FAD
  exact vdBReadOuterMatchingEquiv FAD (originalWordStart q r) f E.coords

/-- The actual right-associated tensor, with the initial label on its
inner pair for the second balancing. -/
def vdBOriginalIndexedTripleRightMatchingEquiv :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup E.carrier := E.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.right
    letI : Module (I → k) E.carrier := E.left
    letI : Module (I → k) QDE := vdBOriginalIndexedPairLeftModule D E
    letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
    (A.carrier ⊗[I → k] QDE) ≃ₗ[I → k] (JR → k) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.right
  letI : Module (I → k) E.carrier := E.left
  letI : Module (I → k) QDE := vdBOriginalIndexedPairLeftModule D E
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (MDE → k) := endpointModule (k:=k) SDE
  letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
  letI : Fintype (OriginalLengthWord q n) := vdBTripleWordFintype q n
  letI : Fintype (OriginalLengthWord q m) := vdBTripleWordFintype q m
  letI : Fintype (OriginalLengthWord q r) := vdBTripleWordFintype q r
  letI : Fintype MDE := Fintype.ofFinite MDE
  let f : A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) :=
    vdBIndexedLayerCoordEquiv A (originalWordFinish q n)
  let g : QDE ≃ₗ[I → k] (MDE → k) := vdBOriginalIndexedPairExteriorEquiv D E SDE
  exact vdBReadOuterMatchingEquiv (originalWordFinish q n) SDE f g

#print axioms vdBOriginalIndexedTripleLeftMatchingEquiv
#print axioms vdBOriginalIndexedTripleRightMatchingEquiv
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
