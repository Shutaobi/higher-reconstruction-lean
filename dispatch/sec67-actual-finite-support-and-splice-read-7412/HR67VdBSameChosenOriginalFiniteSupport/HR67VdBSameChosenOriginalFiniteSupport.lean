import HigherReconstruction.HR67VdBSameChosenNativePowers
import HigherReconstruction.HR67GZOriginalNativeLengthProduct
import HigherReconstruction.GZLiteralFiniteCut

/-! At one word in the original finite truncation, the finite sum of
the same chosen homogeneous powers reads exactly the single layer of
that word's length. The truncation is the pre-existing Literal.reduce,
not a new coordinate quotient or a cohomological-degree cut. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped BigOperators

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

local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta

theorem vdBSameChosenFiniteSupport_originalReduce (N : ℕ)
    (x : (n : ℕ) → (P n).carrier) (p : Literal.Short Γv N) :
    Literal.reduce Γv N
        (∑ n ∈ Finset.range (N+1), originalLengthZeroExtend Γv n ((P n).read (x n))) p =
      (P p.val.arrows.length).read (x p.val.arrows.length) ⟨p.val,rfl⟩ := by
  let τ : ((Γv).Path → k) →ₗ[k] k :=
    (LinearMap.proj p).comp (Literal.reduce (k:=k) Γv N)
  let a := p.val.arrows.length
  have hN : a ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le p.property)
  change τ (∑ n ∈ Finset.range (N+1), originalLengthZeroExtend Γv n ((P n).read (x n))) =
    (P a).read (x a) ⟨p.val,rfl⟩
  rw [map_sum, Finset.sum_eq_single_of_mem a hN]
  · change originalLengthZeroExtend Γv a ((P a).read (x a)) p.val = _
    exact originalLengthZeroExtend_read Γv a ((P a).read (x a)) ⟨p.val,rfl⟩
  · intro n _ hn
    change originalLengthZeroExtend Γv n ((P n).read (x n)) p.val = 0
    exact dif_neg (Ne.symm hn)

#print axioms vdBSameChosenFiniteSupport_originalReduce
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
