import HigherReconstruction.HR67GZOriginalLengthCoordinateConvolution
import HigherReconstruction.HR67VdBSameChosenOriginalReduceSplice
import HigherReconstruction.HR67VdBSameChosenPureSpliceInputs
import HigherReconstruction.HR67VdBSameChosenLengthRetag

/-! Comparing arbitrary families of the same chosen powers,
at one literal original word. The finite sum is indexed by that
word's length, and uses the existing homogeneous splice on each
summand. No new homogeneous multiplication or completion is used. -/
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
local notation "splice" => vdBSameChosenSplicePure LX RX LY RY commX commY basis eta

/-- Pack the unchanged layer reads by the inverse of the original length
reindexing. Its value at a path is just the read at that path's length. -/
def vdBSameChosenLengthPhi (x : (n : ℕ) → (P n).carrier) : (Γv).Path → k :=
  (originalLengthCoordinates (k:=k) Γv).symm (fun n => (P n).read (x n))

local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta

theorem vdBSameChosenLengthPhi_coordinates (x : (n : ℕ) → (P n).carrier) (n : ℕ) :
    originalLengthCoordinates (k:=k) Γv (Φ x) n = (P n).read (x n) :=
  congrFun ((originalLengthCoordinates (k:=k) Γv).apply_symm_apply (fun d => (P d).read (x d))) n

private def vdBSameChosenLengthConvolutionTerm (x y : (n : ℕ) → (P n).carrier) (d : ℕ) (a : ℕ × ℕ) :
    (P d).carrier := by
  letI : AddCommGroup (P d).carrier := (P d).add
  letI : AddCommGroup (P (a.1+a.2)).carrier := (P (a.1+a.2)).add
  exact if h : a.1+a.2 = d then
    vdBIndexedCarrierRetag P h (splice a.1 a.2 (x a.1) (y a.2))
  else 0

local notation "term" => vdBSameChosenLengthConvolutionTerm LX RX LY RY commX commY basis eta

def vdBSameChosenLengthConvolution (x y : (n : ℕ) → (P n).carrier) (d : ℕ) : (P d).carrier := by
  letI : AddCommGroup (P d).carrier := (P d).add
  exact ∑ a ∈ Finset.antidiagonal d, term x y d a

local notation "conv" => vdBSameChosenLengthConvolution LX RX LY RY commX commY basis eta

private theorem vdBSameChosenLengthConvolutionTerm_read (x y : (n : ℕ) → (P n).carrier) (d : ℕ)
    (a : ℕ × ℕ) (h : a.1+a.2 = d) (p : OriginalLengthWord Γv d) :
    (P d).read (term x y d a) p =
      originalLengthZeroExtend Γv (a.1+a.2) (originalNativeLengthProduct Γv
        ((P a.1).read (x a.1)) ((P a.2).read (y a.2))) p.val := by
  let C := P (a.1+a.2)
  letI : AddCommGroup C.carrier := C.add
  letI : AddCommGroup (P d).carrier := (P d).add
  let u : C.carrier := splice a.1 a.2 (x a.1) (y a.2)
  let p' : OriginalLengthWord Γv (a.1+a.2) := ⟨p.val, p.property.trans h.symm⟩
  let t : Literal.Short Γv d := ⟨p.val, le_of_eq p.property⟩
  let f := originalLengthZeroExtend Γv a.1 ((P a.1).read (x a.1))
  let g := originalLengthZeroExtend Γv a.2 ((P a.2).read (y a.2))
  have hterm : term x y d a = vdBIndexedCarrierRetag P h u := by
    simp only [vdBSameChosenLengthConvolutionTerm, dif_pos h, u]
  have hred :
      Literal.prod f g p.val = originalLengthZeroExtend Γv (a.1+a.2) (C.read u) p.val :=
    congrFun (vdBSameChosenSplice_originalReduce_tmul LX RX LY RY commX commY basis eta
      d a.1 a.2 (x a.1) (y a.2)) t
  calc
    _ = (P d).read (vdBIndexedCarrierRetag P h u) p :=
      congrArg (fun v => (P d).read v p) hterm
    _ = C.read u p' := vdBIndexedCarrierRetag_read P h u p.val p'.property
    _ = originalLengthZeroExtend Γv (a.1+a.2) (C.read u) p.val :=
      (originalLengthZeroExtend_read Γv (a.1+a.2) (C.read u) p').symm
    _ = Literal.prod f g p.val := hred.symm
    _ = _ := (congrFun (originalLengthZeroExtend_product Γv
      ((P a.1).read (x a.1)) ((P a.2).read (y a.2))) p.val).symm

theorem vdBSameChosenPhi_convolution_coeff (x y : (n : ℕ) → (P n).carrier) (p : (Γv).Path) :
    Literal.prod (Φ x) (Φ y) p = Φ (conv x y) p := by
  let d := p.arrows.length
  let A := P d
  letI : AddCommGroup A.carrier := A.add
  let w : OriginalLengthWord Γv d := ⟨p, rfl⟩
  let eval : (OriginalLengthWord Γv d → k) →+ k :=
    { toFun := fun f => f w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let read : A.carrier →+ k := eval.comp A.readAddEquiv.toAddMonoidHom
  let c := Finset.antidiagonal d
  let native (a : ℕ × ℕ) := originalLengthZeroExtend Γv (a.1+a.2)
    (originalNativeLengthProduct Γv ((P a.1).read (x a.1)) ((P a.2).read (y a.2))) p
  change Literal.prod (Φ x) (Φ y) p = read (∑ a ∈ c, term x y d a)
  calc
    _ = ∑ a ∈ c, native a := by
      refine (originalProd_by_word_length Γv (Φ x) (Φ y) p).trans ?_
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [native]
      rw [vdBSameChosenLengthPhi_coordinates LX RX LY RY commX commY basis eta x a.1,
        vdBSameChosenLengthPhi_coordinates LX RX LY RY commX commY basis eta y a.2]
    _ = ∑ a ∈ c, read (term x y d a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (vdBSameChosenLengthConvolutionTerm_read LX RX LY RY commX commY basis eta
        x y d a (Finset.mem_antidiagonal.mp ha) w).symm
    _ = _ := by rw [map_sum]

#print axioms vdBSameChosenLengthPhi_coordinates
#print axioms vdBSameChosenLengthConvolution
#print axioms vdBSameChosenPhi_convolution_coeff
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
