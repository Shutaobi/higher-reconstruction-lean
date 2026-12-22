import HigherReconstruction.HR67VdBSameChosenTripleAdditiveRoutesPure

/-! Extend the exact original pure comparison to the whole actual
left-associated balanced tensor. The two additive maps compare the
same chosen splice through the exact original associator. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I X Y : Type u} [Field k] [Fintype I]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {B : I → I → Type u} [∀ i j, Finite (B i j)]
  (LX RX : (I → k) →ₐ[k] Module.End k X) (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

local notation "J" => Letter I (VdBChosenArrowIndex B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "leftRoute" => vdBSameChosenTripleLeftAdd LX RX LY RY commX commY basis eta
local notation "rightRoute" => vdBSameChosenTripleRightAdd LX RX LY RY commX commY basis eta

theorem vdBSameChosenTripleAdditiveRoutes_eq (n m r : ℕ) :
    leftRoute n m r = rightRoute n m r := by
  letI : Fintype J := vdBSameChosenLetterFintype B
  let A := P n
  let D := P m
  let E := P r
  let W := P (n+(m+r))
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup E.carrier := E.add
  letI : AddCommGroup W.carrier := W.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) E.carrier := E.left
  let Q := A.carrier ⊗[I → k] D.carrier
  letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
  let F : (Q ⊗[I → k] E.carrier) →+ W.carrier := leftRoute n m r
  let G : (Q ⊗[I → k] E.carrier) →+ W.carrier := rightRoute n m r
  change F = G
  apply AddMonoidHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul u z =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | tmul x y =>
      exact vdBSameChosenTripleAdditiveRoutes_pure LX RX LY RY commX commY basis eta n m r x y z
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

#print axioms vdBSameChosenTripleAdditiveRoutes_eq
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
