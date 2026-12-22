import HigherReconstruction.HR67VdBSameChosenPureSpliceInputs
import HigherReconstruction.HR67VdBSpliceSuccOriginalCut

/-! One recursive comparison on one actual pure input and its
unchanged original word. No associator on iterated tensor domains and
no equality of whole maps is claimed. -/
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

local notation "V" => VdBActualGeneratorSpace k I X Y
local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "H" => vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta

local notation "head" => vdBSameChosenHeadPure LX RX LY RY commX commY basis eta
local notation "splice" => vdBSameChosenSplicePure LX RX LY RY commX commY basis eta

theorem vdBSameChosenSpliceSuccPure_read (n m : ℕ) (v : V) (x : (P n).carrier)
    (y : (P m).carrier) (z : OriginalWordJunction Γv (n+m)) :
    let p := originalJunctionEquiv Γv (n+m) z
    (P ((n+1)+m)).read (splice (n+1) m (head n v x) y) (vdBSpliceSuccPathLeft Γv n m p) =
      (P ((n+m)+1)).read (head (n+m) v (splice n m x y)) p := by
  let p := originalJunctionEquiv Γv (n+m) z
  let pL := vdBSpliceSuccPathLeft Γv n m p
  let tail := vdBOriginalLengthCutAt Γv n m z.val.2
  let cut := vdBOriginalLengthCutAt Γv (n+1) m pL
  let e := originalJunctionEquiv Γv n
  let small := e.symm cut.val.1
  have hcut : small.val.1 = z.val.1 ∧ small.val.2 = tail.val.1 ∧ cut.val.2 = tail.val.2 :=
    vdBSpliceSuccOriginalCut_matches Γv n m z
  have hhead : (P (n+1)).read (head n v x) cut.val.1 =
      H v z.val.1 * (P n).read x tail.val.1 := by
    calc
      _ = (P (n+1)).read (head n v x) (e small) :=
        congrArg ((P (n+1)).read (head n v x)) (e.apply_symm_apply cut.val.1).symm
      _ = H v small.val.1 * (P n).read x small.val.2 :=
        vdBSameChosenHeadPure_read LX RX LY RY commX commY basis eta n v x small
      _ = _ := by rw [hcut.1, hcut.2.1]
  change (P ((n+1)+m)).read (splice (n+1) m (head n v x) y) pL =
    (P ((n+m)+1)).read (head (n+m) v (splice n m x y)) p
  calc
    _ = (P (n+1)).read (head n v x) cut.val.1 * (P m).read y cut.val.2 :=
      vdBSameChosenSplicePure_read LX RX LY RY commX commY basis eta (n+1) m (head n v x) y pL
    _ = (H v z.val.1 * (P n).read x tail.val.1) * (P m).read y tail.val.2 := by
      rw [hhead, hcut.2.2]
    _ = H v z.val.1 * ((P n).read x tail.val.1 * (P m).read y tail.val.2) := mul_assoc _ _ _
    _ = H v z.val.1 * (P (n+m)).read (splice n m x y) z.val.2 :=
      congrArg (fun t : k => H v z.val.1 * t)
        (vdBSameChosenSplicePure_read LX RX LY RY commX commY basis eta n m x y z.val.2).symm
    _ = _ := (vdBSameChosenHeadPure_read LX RX LY RY commX commY basis eta (n+m) v
      (splice n m x y) z).symm

#print axioms vdBSameChosenSpliceSuccPure_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
