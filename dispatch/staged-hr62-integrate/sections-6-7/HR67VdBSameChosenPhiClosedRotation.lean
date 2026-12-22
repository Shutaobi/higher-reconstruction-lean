import HigherReconstruction.HR67VdBSameChosenPhiHamiltonianPrefix
import HigherReconstruction.HR67GZLiteralOneLetterSuffixCoefficient

/-! The second ordered sum of the same chosen μ and its comparison on
one actual closed path. The only input to the rotation step is the
left/right balance of the same normalized time equation; it does not
assume a cyclic representative or any all-degree chain comparison. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical BigOperators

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
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta


local notation "J₀" => VdBChosenArrowIndex B
local notation "fwd" => vdBSameChosenCompletedForward LX RX LY RY commX commY basis eta
local notation "conv" => vdBSameChosenLengthConvolution LX RX LY RY commX commY basis eta
local notation "barL" => vdBSameChosenHamiltonianPrefix LX RX LY RY commX commY basis eta

def vdBSameChosenHamiltonianSuffix
    (s : Finset J₀) (x : J₀ → ((n : ℕ) → (P n).carrier)) (n : ℕ) : (P n).carrier := by
  letI : AddCommGroup (P n).carrier := (P n).add
  exact -(∑ b ∈ s, conv (x b) (fwd b) n)

local notation "barR" => vdBSameChosenHamiltonianSuffix LX RX LY RY commX commY basis eta

theorem vdBSameChosenPhi_hamiltonianSuffix_coeff
    (s : Finset J₀) (x : J₀ → ((n : ℕ) → (P n).carrier))
    (a : J₀) (ha : a ∈ s) (p : (Γv).Path)
    (hp : finish Γv p.start p.arrows = (Γv).src (PCDual.GZ.original a)) :
    Φ (barR s x) (Literal.originalAppendMarkedLetter p (PCDual.GZ.original a) hp) =
      - Φ (x a) p := by
  let w := Literal.originalAppendMarkedLetter p (PCDual.GZ.original a) hp
  let n := w.arrows.length
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  let u : OriginalLengthWord Γv n := ⟨w, rfl⟩
  let ev : (OriginalLengthWord Γv n → k) →+ k :=
    { toFun := fun f => f u
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let read : A.carrier →+ k := ev.comp A.readAddEquiv.toAddMonoidHom
  have hrow (b : J₀) :
      Literal.prod (Φ (x b)) (Φ (fwd b)) w =
        if (PCDual.GZ.original b : Letter I J₀) = PCDual.GZ.original a
        then Φ (x b) p else 0 := by
    rw [vdBSameChosenLengthPhi_forward_atom LX RX LY RY commX commY basis eta b]
    exact Literal.originalLiteralSuffix_atom_coeff (Φ (x b))
      (PCDual.GZ.original b) (PCDual.GZ.original a) p hp
  change read (-(∑ b ∈ s, conv (x b) (fwd b) n)) = _
  calc
    _ = -(∑ b ∈ s, Φ (conv (x b) (fwd b)) w) := by
      calc
        _ = -(∑ b ∈ s, read (conv (x b) (fwd b) n)) := by rw [map_neg, map_sum]
        _ = _ := rfl
    _ = -(∑ b ∈ s, Literal.prod (Φ (x b)) (Φ (fwd b)) w) := by
      apply congrArg (fun y : k => -y)
      apply Finset.sum_congr rfl
      intro b _
      exact (vdBSameChosenPhi_convolution_coeff LX RX LY RY commX commY basis eta
        (x b) (fwd b) w).symm
    _ = _ := by
      apply congrArg (fun y : k => -y)
      rw [Finset.sum_eq_single_of_mem a ha]
      · exact (hrow a).trans (if_pos rfl)
      · intro b _ hb
        have hba : (PCDual.GZ.original b : Letter I J₀) ≠ PCDual.GZ.original a :=
          fun h => hb (Sum.inl.inj (Sum.inl.inj h))
        exact (hrow b).trans (if_neg hba)

/-- Move one marked occurrence from the beginning to the end of the
same closed path, using the two literal exact cut formulas. -/
theorem vdBSameChosenPhi_hamiltonian_closed_rotation
    (s : Finset J₀) (x : J₀ → ((n : ℕ) → (P n).carrier))
    (balance : ∀ n, barL s x n = barR s x n)
    (a : J₀) (ha : a ∈ s) (p : (Γv).Path)
    (hs : p.start = (Γv).dst (PCDual.GZ.original a))
    (hf : finish Γv p.start p.arrows = (Γv).src (PCDual.GZ.original a)) :
    let w : (Γv).Path :=
      ⟨(Γv).src (PCDual.GZ.original a), PCDual.GZ.original a :: p.arrows, ⟨rfl, hs ▸ p.valid⟩⟩
    Φ (barL s x) w =
      Φ (barL s x) (Literal.originalAppendMarkedLetter p (PCDual.GZ.original a) hf) := by
  let w' := Literal.originalAppendMarkedLetter p (PCDual.GZ.original a) hf
  calc
    _ = -Φ (x a) p :=
      vdBSameChosenPhi_hamiltonianPrefix_coeff LX RX LY RY commX commY basis eta s x a ha p hs
    _ = Φ (barR s x) w' :=
      (vdBSameChosenPhi_hamiltonianSuffix_coeff LX RX LY RY commX commY basis eta s x a ha p hf).symm
    _ = _ := congrArg (fun y => Φ y w') (funext balance).symm

#print axioms vdBSameChosenPhi_hamiltonianSuffix_coeff
#print axioms vdBSameChosenPhi_hamiltonian_closed_rotation
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
