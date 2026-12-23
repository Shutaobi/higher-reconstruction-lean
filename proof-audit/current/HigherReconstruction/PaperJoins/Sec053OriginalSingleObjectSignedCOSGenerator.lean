import HigherReconstruction.PaperJoins.Sec053SameModelOneObjectPositiveRows
import HigherReconstruction.PaperJoins.Sec025COSOriginalUniversalRowsCanonicalQ
import HigherReconstruction.HHCOSInput

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open scoped Classical

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)

private abbrev o : PUnit.{1} := PUnit.unit
private abbrev H := OneNativeObject.incidence J
private abbrev V := OneNativeObject.objectwise M hm
abbrev originalUnitCarrier53 := (Macro (OneNativeObject.incidence J) PUnit.unit PUnit.unit →₀ k) ⧸
  unitSpan (OneNativeObject.objectwise M hm) PUnit.unit PUnit.unit

private theorem onePath (w : List J) : (OneNativeObject.incidence J).Path o o w := by
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (a:=a) rfl rfl ih

/-- On positive words this is a single physical block, not the product
of the one-letter classes. The empty Taylor word is zero. -/
def chosenGenerator53 (w : List J) : originalUnitCarrier53 M hm :=
  if e : w=[] then 0 else cls (V M hm) (block w (onePath w) e)

def chosenGeneratorRow53 : Words k J →ₗ[k] originalUnitCarrier53 M hm :=
  Finsupp.linearCombination k (fun a : FreeMonoid J => chosenGenerator53 M hm a.toList)

theorem chosenGenerator_word53 (w : List J) :
    chosenGeneratorRow53 M hm (word w) = chosenGenerator53 M hm w :=
  (Finsupp.linearCombination_single (v:=fun a : FreeMonoid J => chosenGenerator53 M hm a.toList)
    k 1 (FreeMonoid.ofList w)).trans (one_smul _ _)

theorem chosenGenerator_empty53 : chosenGeneratorRow53 M hm (word []) = 0 := by
  rw [chosenGenerator_word53, chosenGenerator53, dif_pos rfl]

theorem chosenGenerator_positive53 (w : List J) (nw : w ≠ []) (p : (H (J:=J)).Path o o w) :
    chosenGeneratorRow53 M hm (word w) = cls (V M hm) (block w p nw) := by
  rw [chosenGenerator_word53, chosenGenerator53, dif_neg nw]

theorem chosenGenerator_mark53 : chosenGeneratorRow53 M hm (word [M.u]) = cls (V M hm) (empty (H (J:=J)) o) :=
  (chosenGenerator_positive53 M hm [M.u] (by simp) (onePath _)).trans (eta_is_local_empty (V M hm) o)

theorem chosenGenerator_strict53 (w : List J) (hu : M.u ∈ w) (long : 2 ≤ w.length) :
    chosenGeneratorRow53 M hm (word w) = 0 := by
  have ne : w ≠ [] := by rintro rfl; simp at long
  rw [chosenGenerator_positive53 M hm w ne (onePath w)]
  apply (Submodule.Quotient.mk_eq_zero (unitSpan (V M hm) o o)).mpr
  exact Submodule.subset_span (Rel.marked (W:=V M hm) o o (empty (H (J:=J)) o) (empty (H (J:=J)) o)
    w (onePath w) ne long o hu)

theorem chosenGenerator_grade53 (w : List J) :
    chosenGeneratorRow53 M hm (word w) ∈ originalCobarSlice21 (V M hm) o o (degree M.g w+1) := by
  by_cases e : w=[]
  · subst w
    rw [chosenGenerator_empty53]
    exact Submodule.zero_mem _
  rw [chosenGenerator_positive53 M hm w e (onePath w)]
  let P := block w (onePath w) e
  have hd : macroIntDegree21 M.g P = degree M.g w+1 := by
    change (degree M.g w+1)+0=_
    exact add_zero _
  exact hd ▸ (actualRowMacroPiece39 (V M hm) P).property

private theorem readAllPositive :
    (chosenGeneratorRow53 M hm).comp (originalPositiveIntoWords21 k (H (J:=J)) o o) =
      (unitSpan (V M hm) o o).mkQ.comp (actualRowBlockLift39 k (H (J:=J)) o o) := by
  apply Finsupp.lhom_ext
  intro a c
  have scale : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [scale, map_smul, map_smul]
  apply congrArg (fun z : originalUnitCarrier53 M hm => c • z)
  change chosenGeneratorRow53 M hm (originalPositiveIntoWords21 k (H (J:=J)) o o (Finsupp.single a 1)) =
    (unitSpan (V M hm) o o).mkQ (Finsupp.mapDomain
      (fun z : OriginalPositivePath21 (H (J:=J)) o o => block z.val z.property.1 z.property.2) (Finsupp.single a 1))
  rw [originalPositiveIntoWords_atom21, Finsupp.mapDomain_single]
  exact chosenGenerator_positive53 M hm a.val a.property.2 a.property.1

private theorem readInsertion (w : OriginalPositivePath21 (H (J:=J)) o o) :
    chosenGeneratorRow53 M hm (M.b (word w.val)) =
      (unitSpan (V M hm) o o).mkQ (actualRowInsertionLift39 (V M hm) w) := by
  rw [← OneNativeObject.positiveBar M, ← actualRowPositiveInsertion_read39 (V M hm) w]
  exact LinearMap.congr_fun (readAllPositive M hm) _

private theorem readPair (l r : List J) :
    (unitSpan (V M hm) o o).mkQ (actualRowPairLift39 k (H (J:=J)) M.g o o l r) =
      koszulSign k (degree M.g l) • actualOriginalQuotPaste21 (V M hm) o o o
        (chosenGeneratorRow53 M hm (word l)) (chosenGeneratorRow53 M hm (word r)) := by
  by_cases nl : l=[]
  · subst l
    simp [actualRowPairLift39, chosenGenerator_empty53]
  by_cases nr : r=[]
  · subst r
    simp [actualRowPairLift39, nl, chosenGenerator_empty53]
  have ep : ∃ t, (H (J:=J)).Path o t l ∧ (H (J:=J)).Path t o r := ⟨o, onePath l, onePath r⟩
  have agree : paste (block l ep.choose_spec.1 nl) (block r ep.choose_spec.2 nr) =
    paste (block l (onePath l) nl) (block r (onePath r) nr) := Subtype.ext rfl
  unfold actualRowPairLift39
  rw [dif_neg nl, dif_neg nr, dif_pos ep, map_smul, agree,
    chosenGenerator_positive53 M hm l nl (onePath l), chosenGenerator_positive53 M hm r nr (onePath r)]
  exact congrArg (fun z : originalUnitCarrier53 M hm => koszulSign k (degree M.g l) • z)
    (actualRowPaste_cls39 (V M hm) (block l (onePath l) nl) (block r (onePath r) nr)).symm

def originalGeneratorCuts53 (w : List J) : originalUnitCarrier53 M hm :=
  ((splits w).map (fun t => koszulSign k (degree M.g t.1) • actualOriginalQuotPaste21 (V M hm) o o o
    (chosenGeneratorRow53 M hm (word t.1)) (chosenGeneratorRow53 M hm (word t.2)))).sum

private theorem readCuts (w : OriginalPositivePath21 (H (J:=J)) o o) :
    (unitSpan (V M hm) o o).mkQ (actualRowCutsLift39 k (H (J:=J)) M.g w) = originalGeneratorCuts53 M hm w.val := by
  simpa only [actualRowCutsLift39, originalGeneratorCuts53, map_list_sum, List.map_map, Function.comp_def]
    using congrArg List.sum (List.map_congr_left (l:=splits w.val)
      (fun t _ => readPair M hm t.1 t.2))

set_option maxHeartbeats 800000 in
/-- This is the native suspended Taylor sign at *every* original word.
The auxiliary differential is −q, with q the already named differential.
The source M.b, the unit, the marked words and all the cuts stay fixed. -/
theorem originalSignedCobarGeneratorEquation53 (w : List J) :
    chosenGeneratorRow53 M hm (M.b (word w)) =
      -((-(originalCobarQuotD21 (V M hm) o o)) (chosenGeneratorRow53 M hm (word w))) +
        originalGeneratorCuts53 M hm w := by
  rw [LinearMap.neg_apply, neg_neg]
  by_cases e : w=[]
  · subst w
    have h0 : M.b (word []) = 0 := by simp [Model.b, insertionBar_word, insertionSites, splits]
    simp [h0, chosenGenerator_empty53, originalGeneratorCuts53, splits]
  let a : OriginalPositivePath21 (H (J:=J)) o o := ⟨w, onePath w, e⟩
  let K := unitSpan (V M hm) o o
  let D := originalCobarLiftD21 (V M hm) o o
  let q := originalCobarQuotD21 (V M hm) o o
  have qmk : q (chosenGeneratorRow53 M hm (word w)) =
      K.mkQ (D (Finsupp.single (block a.val a.property.1 a.property.2) 1)) := by
    rw [chosenGenerator_positive53 M hm w e (onePath w)]
    exact (originalCobarQuotD_certificate21 (V M hm) o o).2.1 _
  calc
    chosenGeneratorRow53 M hm (M.b (word w)) = K.mkQ (actualRowInsertionLift39 (V M hm) a) :=
      readInsertion M hm a
    _ = K.mkQ (D (Finsupp.single (block a.val a.property.1 a.property.2) 1)) +
        K.mkQ (actualRowCutsLift39 k (H (J:=J)) M.g a) :=
      (congrArg K.mkQ (actualRowNamedLiftTwisting39 (V M hm) a)).trans (map_add K.mkQ _ _)
    _ = q (chosenGeneratorRow53 M hm (word w)) + originalGeneratorCuts53 M hm w :=
      congrArg₂ (·+·) qmk.symm (readCuts M hm a)

#print axioms chosenGenerator_mark53
#print axioms chosenGenerator_strict53
#print axioms chosenGenerator_grade53
#print axioms originalSignedCobarGeneratorEquation53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
