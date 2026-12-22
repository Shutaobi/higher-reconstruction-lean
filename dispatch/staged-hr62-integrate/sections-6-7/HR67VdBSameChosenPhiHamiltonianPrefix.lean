import HigherReconstruction.HR67VdBSameChosenPhiGenerator
import HigherReconstruction.HR67VdBChosenGeneratorLiteralAtoms
import HigherReconstruction.HR67GZLiteralPrimitiveAndPrefixDifferential

/-! The chosen tensor-side prefix expression of VdB (11.10).
The family x can later be the actual d_T images of the same opposite
η-duals. Here only the exact chosen convolution and one literal
coefficient are used; no claim about d_T or cyclic symmetry is assumed. -/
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
local notation "gen" => vdBSameChosenCompletedGenerator LX RX LY RY commX commY basis eta
local notation "conv" => vdBSameChosenLengthConvolution LX RX LY RY commX commY basis eta

def vdBSameChosenCompletedForward (a : J₀) :
    (n : ℕ) → (P n).carrier :=
  gen ((vdBActualGeneratorCornerEquiv LX RX LY RY commX commY).symm
    (vdBChosenForwardGeneratorBlock basis a.1 a.2.1 a.2.2))

local notation "fwd" => vdBSameChosenCompletedForward LX RX LY RY commX commY basis eta

theorem vdBSameChosenLengthPhi_forward_atom (a : J₀) :
    Φ (fwd a) = Literal.atom (q:=Γv) a.1 [PCDual.GZ.original a] := by
  obtain ⟨i,j,a⟩ := a
  let C := vdBActualGeneratorCornerEquiv LX RX LY RY commX commY
  let z := vdBChosenForwardGeneratorBlock basis i j a
  calc
    _ = vdBNativeOneLetterInsert Γv
        (vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta (C.symm z)) :=
      vdBSameChosenLengthPhi_generator LX RX LY RY commX commY basis eta (C.symm z)
    _ = vdBChosenNativeGeneratorMap basis eta z := by
      change vdBChosenNativeGeneratorMap basis eta (C (C.symm z)) = _
      rw [C.apply_symm_apply]
    _ = _ := vdBChosenNativeForwardGenerator_atom basis eta i j a

/-- The finite sum of the existing chosen splices, with the sign in
(11.10) at dimension 3. The complete products and all labels are unchanged. -/
def vdBSameChosenHamiltonianPrefix
    (s : Finset J₀) (x : J₀ → ((n : ℕ) → (P n).carrier)) (n : ℕ) : (P n).carrier := by
  letI : AddCommGroup (P n).carrier := (P n).add
  exact -(∑ b ∈ s, conv (fwd b) (x b) n)

local notation "bar" => vdBSameChosenHamiltonianPrefix LX RX LY RY commX commY basis eta

theorem vdBSameChosenPhi_hamiltonianPrefix_coeff
    (s : Finset J₀) (x : J₀ → ((n : ℕ) → (P n).carrier))
    (a : J₀) (ha : a ∈ s) (p : (Γv).Path)
    (hp : p.start = (Γv).dst (PCDual.GZ.original a)) :
    let w : (Γv).Path :=
      ⟨(Γv).src (PCDual.GZ.original a), PCDual.GZ.original a :: p.arrows, ⟨rfl, hp ▸ p.valid⟩⟩
    Φ (bar s x) w = - Φ (x a) p := by
  let w : (Γv).Path :=
    ⟨(Γv).src (PCDual.GZ.original a), PCDual.GZ.original a :: p.arrows, ⟨rfl, hp ▸ p.valid⟩⟩
  let n := w.arrows.length
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  let u : OriginalLengthWord Γv n := ⟨w, rfl⟩
  let ev : (OriginalLengthWord Γv n → k) →+ k :=
    { toFun := fun f => f u
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let read : A.carrier →+ k := ev.comp A.readAddEquiv.toAddMonoidHom
  let t : (Γv).Path := ⟨(Γv).dst (PCDual.GZ.original a), p.arrows, w.valid.2⟩
  have ht : t = p := by
    obtain ⟨j, l, hl⟩ := p
    change j = (Γv).dst (PCDual.GZ.original a) at hp
    subst j
    rfl
  have hrow (b : J₀) :
      Literal.prod (Φ (fwd b)) (Φ (x b)) w =
        if (PCDual.GZ.original b : Letter I J₀) = PCDual.GZ.original a
        then Φ (x b) p else 0 := by
    rw [vdBSameChosenLengthPhi_forward_atom LX RX LY RY commX commY basis eta b]
    simpa only [ht] using
      (Literal.originalLiteralPrefix_atom_coeff (q:=Γv) (Φ (x b))
        (PCDual.GZ.original b) (PCDual.GZ.original a)
        ((Γv).src (PCDual.GZ.original a)) p.arrows w.valid)
  change read (-(∑ b ∈ s, conv (fwd b) (x b) n)) = _
  calc
    _ = -(∑ b ∈ s, Φ (conv (fwd b) (x b)) w) := by
      calc
        _ = -(∑ b ∈ s, read (conv (fwd b) (x b) n)) := by rw [map_neg, map_sum]
        _ = _ := rfl
    _ = -(∑ b ∈ s, Literal.prod (Φ (fwd b)) (Φ (x b)) w) := by
      apply congrArg (fun y : k => -y)
      apply Finset.sum_congr rfl
      intro b _
      exact (vdBSameChosenPhi_convolution_coeff LX RX LY RY commX commY basis eta
        (fwd b) (x b) w).symm
    _ = _ := by
      apply congrArg (fun y : k => -y)
      rw [Finset.sum_eq_single_of_mem a ha]
      · exact (hrow a).trans (if_pos rfl)
      · intro b _ hb
        have hba : (PCDual.GZ.original b : Letter I J₀) ≠ PCDual.GZ.original a :=
          fun h => hb (Sum.inl.inj (Sum.inl.inj h))
        exact (hrow b).trans (if_neg hba)

#print axioms vdBSameChosenLengthPhi_forward_atom
#print axioms vdBSameChosenHamiltonianPrefix
#print axioms vdBSameChosenPhi_hamiltonianPrefix_coeff
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
