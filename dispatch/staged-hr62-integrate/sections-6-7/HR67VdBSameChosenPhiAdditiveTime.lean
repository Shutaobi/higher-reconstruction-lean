import HigherReconstruction.HR67VdBSameChosenPhiTimeBlock
import HigherReconstruction.HR67VdBSplitVertexIdempotents

/-! The old length-coordinate Φ has an explicit additive inverse.
On this same source, the unchanged total time generator is the sum
of its own marked time generators. This is a source decomposition,
not a new potential or a proof of the normalized time differential. -/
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
local notation "gen" => vdBSameChosenCompletedGenerator LX RX LY RY commX commY basis eta

abbrev VdBSameChosenPhiProduct : Type u := (n : ℕ) → (P n).carrier

local notation "Fam" => VdBSameChosenPhiProduct LX RX LY RY commX commY basis eta

def vdBSameChosenPhiProductAdd : AddCommGroup Fam := by
  letI : ∀ n, AddCommGroup (P n).carrier := fun n => (P n).add
  change AddCommGroup ((n : ℕ) → (P n).carrier)
  infer_instance

local instance : AddCommGroup Fam :=
  vdBSameChosenPhiProductAdd LX RX LY RY commX commY basis eta

def vdBSameChosenLengthPhiInv (y : (Γv).Path → k) (n : ℕ) : (P n).carrier := by
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  exact A.readAddEquiv.symm (fun p => y p.val)

local notation "invΦ" => vdBSameChosenLengthPhiInv LX RX LY RY commX commY basis eta

theorem vdBSameChosenLengthPhi_leftInverse : Function.LeftInverse invΦ Φ := by
  intro x
  funext n
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  change A.readAddEquiv.symm (originalLengthCoordinates (k:=k) Γv (Φ x) n) = x n
  calc
    _ = A.readAddEquiv.symm (A.readAddEquiv (x n)) :=
      congrArg (fun f : OriginalLengthWord Γv n → k => A.readAddEquiv.symm f)
        (vdBSameChosenLengthPhi_coordinates LX RX LY RY commX commY basis eta x n)
    _ = _ := A.readAddEquiv.symm_apply_apply _

theorem vdBSameChosenLengthPhi_rightInverse : Function.RightInverse invΦ Φ := by
  intro y
  funext p
  let n := p.arrows.length
  let A := P n
  letI : AddCommGroup A.carrier := A.add
  let w : OriginalLengthWord Γv n := ⟨p,rfl⟩
  let f : OriginalLengthWord Γv n → k := fun v => y v.val
  change A.readAddEquiv (A.readAddEquiv.symm f) w = f w
  exact congrFun (A.readAddEquiv.apply_symm_apply f) w

def vdBSameChosenLengthPhiAddEquiv : Fam ≃+ ((Γv).Path → k) where
  toFun := Φ
  invFun := invΦ
  left_inv := vdBSameChosenLengthPhi_leftInverse LX RX LY RY commX commY basis eta
  right_inv := vdBSameChosenLengthPhi_rightInverse LX RX LY RY commX commY basis eta
  map_add' x y := by
    funext p
    let n := p.arrows.length
    let A := P n
    letI : AddCommGroup A.carrier := A.add
    let w : OriginalLengthWord Γv n := ⟨p,rfl⟩
    change A.readAddEquiv (x n + y n) w =
      A.readAddEquiv (x n) w + A.readAddEquiv (y n) w
    exact congrFun (A.readAddEquiv.map_add (x n) (y n)) w

/-- Additivity of the same source time block, with no changed generator. -/
def vdBSameChosenSourceTimeBlock : (I → k) →+ Fam where
  toFun s := gen ((0 : X), ((0 : Y), s))
  map_zero' := by
    let A := vdBSameChosenLengthPhiAddEquiv LX RX LY RY commX commY basis eta
    apply A.injective
    calc
      _ = vdBOriginalCompletedTimeMap (vdBChosenQuiver B) 0 :=
        vdBSameChosenLengthPhi_timeBlock LX RX LY RY commX commY basis eta 0
      _ = 0 := map_zero _
      _ = A 0 := (map_zero A).symm
  map_add' s t := by
    let A := vdBSameChosenLengthPhiAddEquiv LX RX LY RY commX commY basis eta
    apply A.injective
    rw [map_add]
    change Φ (gen ((0 : X), ((0 : Y), s + t))) =
      Φ (gen ((0 : X), ((0 : Y), s))) + Φ (gen ((0 : X), ((0 : Y), t)))
    simpa only [vdBSameChosenLengthPhi_timeBlock LX RX LY RY commX commY basis eta] using
      (vdBOriginalCompletedTimeMap (vdBChosenQuiver B)).map_add s t

/-- The actual total-time input of the normalized equation is the
finite sum of its own primitive time blocks, before applying d. -/
theorem vdBSameChosenSourceTimeBlock_total :
    gen ((0 : X), ((0 : Y), (1 : I → k))) =
      ∑ i : I, gen ((0 : X), ((0 : Y), vdBSplitVertex k i)) := by
  let T := vdBSameChosenSourceTimeBlock LX RX LY RY commX commY basis eta
  change T (1 : I → k) = ∑ i : I, T (vdBSplitVertex k i)
  rw [← map_sum, vdBSplitVertex_sum]

#print axioms vdBSameChosenLengthPhi_leftInverse
#print axioms vdBSameChosenLengthPhi_rightInverse
#print axioms vdBSameChosenLengthPhiAddEquiv
#print axioms vdBSameChosenSourceTimeBlock_total
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
