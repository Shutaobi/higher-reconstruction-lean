import HigherReconstruction.LQProof
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21

/-! Compute one genuine two-letter generator of the existing, pre-unit
cobar; the two arguments can have different endpoints. No finite source,
global unit, model-category comparison, or new block algebra is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

open Characteristic.Unfold
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

/-- Reindex the actual letters by ordinary degree. The fiber may be infinite. -/
def originalCOSDegreeLabel21 {A : Type} (g : A → ℤ) :
    A ≃ Sigma (fun n : ℤ => {a : A // g a = n - 1}) where
  toFun a := ⟨g a + 1, ⟨a,by omega⟩⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨n,⟨a,ha⟩⟩
    have en : n = g a + 1 := by omega
    subst n
    rfl

/-- On the original typed pair, the true #6965 cobar differential has
exactly the merged one-block and the ordered two-block product. -/
theorem originalCOS_bareCobBlock_two21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) {i j l : O} (a : HomLabel H i j) (b : HomLabel H j l) :
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma (fun n : ℤ => {x : A // g x = n-1})) :=
      fun w => Finsupp.mapDomain e (m (w.map e.symm))
    bareCobBlockDifferential21 M [e a.val,e b.val] =
      bareCobOneBlockLinear21 k (letter (Finsupp.mapDomain e (m [a.val,b.val]))) -
      koszulSign k (g a.val) •
        (bareCobOneBlock21 k [e a.val] * bareCobOneBlock21 k [e b.val]) := by
  classical
  let J : ℤ → Type := fun n => {x : A // g x = n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let x := e a.val
  let y := e b.val
  change bareCobBlockDifferential21 M [x,y] =
    bareCobOneBlockLinear21 k (letter (Finsupp.mapDomain e (m [a.val,b.val]))) -
      koszulSign k (g a.val) • (bareCobOneBlock21 k [x] * bareCobOneBlock21 k [y])
  have unary0 (z : Sigma J) : M [z] = 0 := by
    change Finsupp.mapDomain e (m [e.symm z]) = 0
    rw [W.minimal.unary, Finsupp.mapDomain_zero]
  have pair : M [x,y] = Finsupp.mapDomain e (m [a.val,b.val]) := rfl
  have ec : koszulSign k (degree (susp J) ([] : List (Sigma J))) = 1 := by
    change koszulSign k 0 = 1
    norm_num [koszulSign]
  have dx : degree (susp J) [x] + 1 - 1 = g a.val := by
    change ((g a.val + 1 - 1) + 0) + 1 - 1 = g a.val
    omega
  have ib : insertionBar (susp J) M (word [x,y]) =
      letter (Finsupp.mapDomain e (m [a.val,b.val])) := by
    have sites : insertionSites [x,y] =
        [([], [x], [y]), ([], [x,y], []), ([x], [y], [])] := rfl
    rw [insertionBar_word, sites]
    change koszulSign k (degree (susp J) []) • (word [] * letter (M [x]) * word [y]) +
      (koszulSign k (degree (susp J) []) • (word [] * letter (M [x,y]) * word []) +
       (koszulSign k (degree (susp J) [x]) • (word [x] * letter (M [y]) * word []) + 0)) = _
    rw [unary0 x, unary0 y, pair]
    simp only [map_zero, word_nil, one_mul, mul_one, mul_zero, zero_mul, smul_zero,
      ec, one_smul, add_zero, zero_add]
  have nilBlock : bareCobOneBlock21 k ([] : List (Sigma J)) = 0 := by
    simp [bareCobOneBlock21]
  have splitL (w : List (Sigma J)) : bareCobSplit21 k [] w = 0 := by
    rw [bareCobSplit21, nilBlock, zero_mul, smul_zero]
  have splitR (w : List (Sigma J)) : bareCobSplit21 k w [] = 0 := by
    rw [bareCobSplit21, nilBlock, mul_zero, smul_zero]
  have sp : splits [x,y] = [([],[x,y]),([x],[y]),([x,y],[])] := rfl
  rw [bareCobBlockDifferential21, ib, sp]
  change _ - (bareCobSplit21 k [] [x,y] +
      (bareCobSplit21 k [x] [y] + (bareCobSplit21 k [x,y] [] + 0))) = _
  rw [splitL, splitR]
  simp only [zero_add, add_zero]
  rw [bareCobSplit21, dx]

#print axioms originalCOS_bareCobBlock_two21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
