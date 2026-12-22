import HigherReconstruction.HR67VdBSameChosenLengthConvolutionRead
import HigherReconstruction.HR67VdBSameChosenGeneratorUnitTail

/-! Insert one vector into the existing full product of the selected powers.
Its first layer is the genuine v tensored with the zero-length unit;
its other layers vanish. The existing Φ reads exactly the original
one-letter coefficients, with no differential or new chart assumed. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical TensorProduct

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
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta

/-- The degree-by-length embedding on the genuine first tensor power. -/
def vdBSameChosenUnitTailVector (v : V) : (P 1).carrier := by
  let A := P 0
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommMonoid A.carrier := A.add.toAddCommMonoid
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  let u : A.carrier := (1 : I → k)
  exact (show V ⊗[I → k] A.carrier from v ⊗ₜ[I → k] u)

local notation "U" => vdBSameChosenUnitTailVector LX RX LY RY commX commY basis eta

def vdBSameChosenCompletedGenerator (v : V) (n : ℕ) : (P n).carrier := by
  letI : AddCommGroup (P n).carrier := (P n).add
  exact if h : n = 1 then cast (congrArg (fun m : ℕ => (P m).carrier) h.symm) (U v) else 0

local notation "gen" => vdBSameChosenCompletedGenerator LX RX LY RY commX commY basis eta

omit [Fintype I] in
private theorem originalOneLetterInsert_at_match {J : Type u} (q : GradedQuiver I J)
    (x : J → k) (a : J) (p : q.Path) (h : p.arrows = [a]) :
    vdBNativeOneLetterInsert q x p = x a := by
  obtain ⟨i,w,hw⟩ := p
  change w = [a] at h
  subst w
  have hi : q.src a = i := hw.1
  subst i
  exact vdBNativeOneLetterInsert_projects q x a

omit [Fintype I] in
private theorem originalOneLetterInsert_off_length {J : Type u} (q : GradedQuiver I J)
    (x : J → k) (p : q.Path) (h : p.arrows.length ≠ 1) :
    vdBNativeOneLetterInsert q x p = 0 := by
  obtain ⟨i,w,hw⟩ := p
  cases w with
  | nil => rfl
  | cons a w =>
      cases w with
      | nil => exact (h rfl).elim
      | cons b w => rfl

theorem vdBSameChosenLengthPhi_generator (v : V) :
    Φ (gen v) = vdBNativeOneLetterInsert Γv (H v) := by
  funext p
  by_cases hp : p.arrows.length = 1
  · let w : OriginalLengthWord Γv 1 := ⟨p, hp⟩
    let e := originalJunctionEquiv Γv 0
    let t := e.symm w
    have het : e t = w := e.apply_symm_apply w
    have ht : t.val.2.val.arrows = [] := by simpa using t.val.2.property
    have hword : p.arrows = [t.val.1] := by
      have h := (originalJunctionEquiv_reads Γv 0 t).2.1
      change (e t).val.arrows = t.val.1 :: t.val.2.val.arrows at h
      rw [het, ht] at h
      exact h
    have hu : gen v 1 = U v := dif_pos (show (1 : ℕ) = 1 from rfl)
    calc
      _ = (P 1).read (gen v 1) w :=
        congrFun (vdBSameChosenLengthPhi_coordinates LX RX LY RY commX commY basis eta (gen v) 1) w
      _ = (P 1).read (U v) w := congrArg (fun z => (P 1).read z w) hu
      _ = H v t.val.1 := (vdBSameChosenGenerator_unitTail_read LX RX LY RY commX commY basis eta v w).1
      _ = _ := (originalOneLetterInsert_at_match Γv (H v) t.val.1 p hword).symm
  · let n := p.arrows.length
    let A := P n
    letI : AddCommGroup A.carrier := A.add
    let w : OriginalLengthWord Γv n := ⟨p, rfl⟩
    have hz : gen v n = (0 : A.carrier) := dif_neg hp
    have hzero : A.read (0 : A.carrier) = 0 := map_zero A.readAddEquiv
    calc
      _ = A.read (gen v n) w := rfl
      _ = A.read (0 : A.carrier) w := congrArg (fun z => A.read z w) hz
      _ = 0 := congrFun hzero w
      _ = _ := (originalOneLetterInsert_off_length Γv (H v) p hp).symm

#print axioms vdBSameChosenUnitTailVector
#print axioms vdBSameChosenLengthPhi_generator
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
