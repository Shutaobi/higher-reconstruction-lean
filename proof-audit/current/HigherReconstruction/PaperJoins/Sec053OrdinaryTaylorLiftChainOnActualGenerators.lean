import HigherReconstruction.PaperJoins.Sec053OneObjectTaylorOriginalPasteGrade
import HigherReconstruction.PaperJoins.Sec053OriginalSingleObjectSignedCOSGenerator

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)
variable {Y : AlgebraDG k} (p : Words k J →ₗ[k] Y.T) (hp : Taylor M Y.W Y.d p)

private abbrev pt53 : PUnit.{1} := PUnit.unit
private theorem ptPath53 (w : List J) : (OneNativeObject.incidence J).Path pt53 pt53 w := by
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (a:=a) rfl rfl ih

/-- Restriction of the genuine unit-ideal quotient reader along the named generator,
including the empty Taylor word. -/
theorem originalTaylorLift_readsGenerator53 (w : List J) :
    originalChosenTaylorLift53 (Y:=Y) M p hm hp (chosenGeneratorRow53 M hm (word w)) =
      p (word w) := by
  by_cases hw : w = []
  · subst w
    rw [chosenGenerator_empty53, map_zero, hp.empty]
  · rw [chosenGenerator_positive53 M hm w hw (ptPath53 w)]
    exact originalChosenTaylorLift_word53 (Y:=Y) M p hm hp w (ptPath53 w) hw

/-- The sign uses the degree of precisely the left word, and multiplication is in
the displayed order; the two factors in the target need not commute. -/
theorem originalTaylorLift_readsGeneratorCuts53 (w : List J) :
    originalChosenTaylorLift53 (Y:=Y) M p hm hp (originalGeneratorCuts53 M hm w) =
      DGSide.quadratic M.g p (word w) := by
  rw [originalGeneratorCuts53, DGSide.quadratic_word]
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change originalChosenTaylorLift53 (Y:=Y) M p hm hp
      (koszulSign k (degree M.g t.1) • actualOriginalQuotPaste21 (OneNativeObject.objectwise M hm)
        pt53 pt53 pt53 (chosenGeneratorRow53 M hm (word t.1))
          (chosenGeneratorRow53 M hm (word t.2))) =
      koszulSign k (degree M.g t.1) • (p (word t.1) * p (word t.2))
  rw [map_smul]
  apply congrArg (fun y : Y.T => koszulSign k (degree M.g t.1) • y)
  exact (originalTaylorQuotRead_paste53 (Y:=Y) M (OneNativeObject.objectwise M hm)
    p hp pt53 pt53 pt53 _ _).trans (congrArg₂ (fun x y : Y.T => x*y)
      (originalTaylorLift_readsGenerator53 (Y:=Y) M hm p hp t.1)
      (originalTaylorLift_readsGenerator53 (Y:=Y) M hm p hp t.2))

/-- On every true generator, the ordinary reader commutes with the signed source
differential, not q itself. No closedness of a higher Taylor value is assumed. -/
theorem originalTaylorLift_signedGeneratorChain53 (w : List J) :
    originalChosenTaylorLift53 (Y:=Y) M p hm hp
      ((-(originalCobarQuotD21 (OneNativeObject.objectwise M hm) pt53 pt53))
        (chosenGeneratorRow53 M hm (word w))) = Y.d (p (word w)) := by
  let L := originalChosenTaylorLift53 (Y:=Y) M p hm hp
  let eta := chosenGeneratorRow53 M hm
  let delta := -(originalCobarQuotD21 (OneNativeObject.objectwise M hm) pt53 pt53)
  have restrictL : L.comp eta = p :=
    HHBarMap.ext_word (originalTaylorLift_readsGenerator53 (Y:=Y) M hm p hp)
  have hs : L (eta (M.b (word w))) =
      -L (delta (eta (word w))) + DGSide.quadratic M.g p (word w) := by
    calc
      _ = L (-(delta (eta (word w))) + originalGeneratorCuts53 M hm w) :=
        congrArg L (originalSignedCobarGeneratorEquation53 M hm w)
      _ = _ := by
        rw [map_add, map_neg]
        exact congrArg (fun z : Y.T => -L (delta (eta (word w))) + z)
          (originalTaylorLift_readsGeneratorCuts53 (Y:=Y) M hm p hp w)
  have ht : p (M.b (word w)) = -Y.d (p (word w)) + DGSide.quadratic M.g p (word w) :=
    LinearMap.congr_fun hp.chain (word w)
  have eq := hs.symm.trans ((LinearMap.congr_fun restrictL (M.b (word w))).trans ht)
  exact neg_inj.mp (add_right_cancel eq)

#print axioms originalTaylorLift_signedGeneratorChain53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
