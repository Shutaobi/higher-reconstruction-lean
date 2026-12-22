import HigherReconstruction.HR67VdBSameChosenNativePowers

/-! Retagging a length preserves the original path and the read of
the actual unchanged indexed carrier. No tensor associator is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
section Retag
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
  (P : (n : ℕ) → VdBLeftIndexedLayer (k:=k) q n) {a b : ℕ}

def vdBIndexedCarrierRetag (h : a = b) :
    letI : AddCommGroup (P a).carrier := (P a).add
    letI : AddCommGroup (P b).carrier := (P b).add
    (P a).carrier ≃+ (P b).carrier := by
  cases h
  letI : AddCommGroup (P a).carrier := (P a).add
  exact AddEquiv.refl _

theorem vdBIndexedCarrierRetag_read (h : a = b) (x : (P a).carrier)
    (p : q.Path) (hp : p.arrows.length = a) :
    letI : AddCommGroup (P a).carrier := (P a).add
    letI : AddCommGroup (P b).carrier := (P b).add
    (P b).read (vdBIndexedCarrierRetag P h x) ⟨p, hp.trans h⟩ =
      (P a).read x ⟨p, hp⟩ := by
  cases h
  rfl

end Retag

section SameChosen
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

theorem vdBSameChosenNativePower_addAssoc_read (n m r : ℕ)
    (x : (P ((n+m)+r)).carrier) (p : (Γv).Path) (hp : p.arrows.length = (n+m)+r) :
    let A := P ((n+m)+r)
    let C := P (n+(m+r))
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup C.carrier := C.add
    C.read (vdBIndexedCarrierRetag P (Nat.add_assoc n m r) x)
        ⟨p, hp.trans (Nat.add_assoc n m r)⟩ =
      A.read x ⟨p,hp⟩ :=
  vdBIndexedCarrierRetag_read P (Nat.add_assoc n m r) x p hp

end SameChosen

#print axioms vdBIndexedCarrierRetag_read
#print axioms vdBSameChosenNativePower_addAssoc_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
