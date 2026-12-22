import HigherReconstruction.HR67VdBSameChosenLengthConvolutionRead
import HigherReconstruction.HR67VdBSplitVertexIdempotents

/-! The scalar entering the source separability contraction is the
literal element of its original length-zero tensor power. It is zero
at every positive length, and the same Φ reads the identical vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical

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

def vdBSameChosenSourceScalarInsert (s : I → k) (n : ℕ) : (P n).carrier := by
  letI : AddCommGroup (P n).carrier := (P n).add
  exact if h : n = 0 then
    cast (congrArg (fun m : ℕ => (P m).carrier) h.symm)
      (show (P 0).carrier from s)
    else 0

local notation "ins₀" => vdBSameChosenSourceScalarInsert LX RX LY RY commX commY basis eta

theorem vdBSameChosenPhi_sourceScalar_coeff (s : I → k) (p : (Γv).Path) :
    Φ (ins₀ s) p = if p.arrows = [] then s p.start else 0 := by
  by_cases hp : p.arrows = []
  · let w : OriginalLengthWord Γv 0 := ⟨p, List.length_eq_zero_iff.mpr hp⟩
    have hi : ins₀ s 0 = (show (P 0).carrier from s) :=
      dif_pos (show (0 : ℕ) = 0 from rfl)
    rw [if_pos hp]
    calc
      _ = (P 0).read (ins₀ s 0) w :=
        congrFun (vdBSameChosenLengthPhi_coordinates LX RX LY RY commX commY basis eta (ins₀ s) 0) w
      _ = (P 0).read s w := congrArg (fun z => (P 0).read z w) hi
      _ = _ := vdBSameChosenNativePower_zero LX RX LY RY commX commY basis eta s w
  · let n := p.arrows.length
    let A := P n
    letI : AddCommGroup A.carrier := A.add
    let w : OriginalLengthWord Γv n := ⟨p,rfl⟩
    have hn : n ≠ 0 := fun h => hp (List.length_eq_zero_iff.mp h)
    have hz : ins₀ s n = (0 : A.carrier) := dif_neg hn
    have hzero : A.read (0 : A.carrier) = 0 := map_zero A.readAddEquiv
    rw [if_neg hp]
    calc
      _ = A.read (ins₀ s n) w := rfl
      _ = A.read (0 : A.carrier) w := congrArg (fun z => A.read z w) hz
      _ = _ := congrFun hzero w

theorem vdBSameChosenPhi_sourceScalar_mark (i : I) :
    Φ (ins₀ (vdBSplitVertex k i)) = Literal.atom (q:=Γv) i [] := by
  funext p
  rw [vdBSameChosenPhi_sourceScalar_coeff]
  by_cases hp : p.arrows = []
  · by_cases hi : p.start = i
    · rw [if_pos hp]
      change (Pi.single i (1 : k) : I → k) p.start =
        (if p.start = i ∧ p.arrows = [] then 1 else 0)
      rw [if_pos ⟨hi,hp⟩, hi, Pi.single_eq_same]
    · simp [Literal.atom, vdBSplitVertex, hp, hi]
  · simp [Literal.atom, hp]

#print axioms vdBSameChosenPhi_sourceScalar_coeff
#print axioms vdBSameChosenPhi_sourceScalar_mark
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
