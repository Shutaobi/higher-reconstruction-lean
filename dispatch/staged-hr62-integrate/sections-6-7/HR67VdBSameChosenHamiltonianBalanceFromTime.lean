import HigherReconstruction.HR67VdBSameChosenPhiClosedRotation
import HigherReconstruction.HR67VdBSameChosenPhiReverseAtom

/-! The actual Peiffer balance behind the one closed-word rotation of
VdB (11.10). The total time is the fixed z in the same chosen first
layer. Only its normalized d, d², and the two signed generator product
reads are inputs. There is no second multiplication or supplied Φ. -/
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
local notation "fwd" => vdBSameChosenCompletedForward LX RX LY RY commX commY basis eta
local notation "rev" => vdBSameChosenCompletedReverse LX RX LY RY commX commY basis eta
local notation "barL" => vdBSameChosenHamiltonianPrefix LX RX LY RY commX commY basis eta
local notation "barR" => vdBSameChosenHamiltonianSuffix LX RX LY RY commX commY basis eta

abbrev VdBSameChosenLengthFamily : Type u := (n : ℕ) → (P n).carrier

local notation "Fam" => VdBSameChosenLengthFamily LX RX LY RY commX commY basis eta

local instance : AddCommGroup Fam := by
  letI : ∀ n, AddCommGroup (P n).carrier := fun n => (P n).add
  change AddCommGroup ((n : ℕ) → (P n).carrier)
  infer_instance

def vdBSameChosenNormalizedTotalTime : Fam :=
  gen ((0 : X), ((0 : Y), (1 : I → k)))

local notation "z₀" => vdBSameChosenNormalizedTotalTime LX RX LY RY commX commY basis eta

theorem vdBSameChosen_hamiltonian_balance_from_time
    (s : Finset J₀) (D : Fam →+ Fam)
    (hsq : D (D z₀) = 0)
    (hnormal : D z₀ = ∑ b ∈ s,
      (conv (fwd b) (rev b.1 b.2.1 b.2.2) -
        conv (rev b.1 b.2.1 b.2.2) (fwd b)))
    (hleft : ∀ b ∈ s, D (conv (fwd b) (rev b.1 b.2.1 b.2.2)) =
      conv (fwd b) (D (rev b.1 b.2.1 b.2.2)))
    (hright : ∀ b ∈ s, D (conv (rev b.1 b.2.1 b.2.2) (fwd b)) =
      conv (D (rev b.1 b.2.1 b.2.2)) (fwd b))) :
    let x : J₀ → Fam := fun b => D (rev b.1 b.2.1 b.2.2)
    ∀ n, barL s x n = barR s x n := by
  let x : J₀ → Fam := fun b => D (rev b.1 b.2.1 b.2.2)
  have hh := congrArg (fun y : Fam => D y) hnormal
  rw [hsq, map_sum] at hh
  have hzero : (0 : Fam) = ∑ b ∈ s, (conv (fwd b) (x b) - conv (x b) (fwd b)) := by
    refine hh.trans ?_
    apply Finset.sum_congr rfl
    intro b hb
    rw [map_sub, hleft b hb, hright b hb]
  have hbalance : ∑ b ∈ s, conv (fwd b) (x b) = ∑ b ∈ s, conv (x b) (fwd b) := by
    rw [Finset.sum_sub_distrib] at hzero
    exact sub_eq_zero.mp hzero.symm
  intro n
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  let e : Fam →+ A.carrier :=
    { toFun := fun y => y n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hn := congrArg (fun y : Fam => e y) hbalance
  simp only [map_sum] at hn
  exact congrArg (fun v : A.carrier => -v) hn

#print axioms vdBSameChosenNormalizedTotalTime
#print axioms vdBSameChosen_hamiltonian_balance_from_time
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
