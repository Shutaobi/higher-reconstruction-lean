import HigherReconstruction.PaperJoins.Sec025OriginalCobarFirstMapLiteralInclusion
import HigherReconstruction.PaperJoins.Sec025COSIndependentTypedLemma39TwoRelationQuotient

/-! Compare the first component in the NATIVE grid to the actual length-one
inclusion in the independently presented relation quotient. This does not
presume a cohomology comparison or a choice of differential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched DiagonalClasses
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def originalCOSFirstFiltrationAtom39 (W : Objectwise H g u m) (i j : O) (n : ℤ)
    (a : PhysicalSourceSlot21 H g i j n) :
    (ActualCobarFreePath21 H i j →₀ k) ⧸ actualCOSRelationSpan39 W i j :=
  (actualCOSRelationSpan39 W i j).mkQ (Finsupp.single
    (cosFreeBlock39 (⟨[a.val.val],.cons a.val.property.1 a.val.property.2 (.nil j),
      List.cons_ne_nil _ _⟩ : OriginalPositivePath21 H i j)) 1)

def originalCOSFirstFiltration39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n →ₗ[k]
      ((ActualCobarFreePath21 H i j →₀ k) ⧸ actualCOSRelationSpan39 W i j) :=
  (Finsupp.linearCombination k (originalCOSFirstFiltrationAtom39 W i j n)).comp
    (originalCOSHomCoordinates21 k H g i j n).toLinearMap

theorem originalCOSFirstFiltration_agrees_native39 (W : Objectwise H g u m)
    (i j : O) (n : ℤ) :
    (actualCOSIndependentUQuotientEquiv39 W i j).toLinearMap.comp
      (originalCOSFirstFiltration39 W i j n) =
    (originalCobarSlice21 W i j n).subtype.comp
      (firstMap (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) i j n) := by
  rw [originalCobarFirstMap_eq_inclusion21]
  let e := originalCOSHomCoordinates21 k H g i j n
  let E := actualCOSIndependentUQuotientEquiv39 W i j
  have core : E.toLinearMap.comp
        (Finsupp.linearCombination k (originalCOSFirstFiltrationAtom39 W i j n)) =
      (originalCobarSlice21 W i j n).subtype.comp
        (Finsupp.linearCombination k (originalCobarUnaryAtom21 W i j n)) := by
    apply Finsupp.lhom_ext
    intro a c
    simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,map_smul]
    apply congrArg (fun z => c • z)
    exact actualCOSIndependentUQuotient_onBlock39 W
      (⟨[a.val.val],.cons a.val.property.1 a.val.property.2 (.nil j),
        List.cons_ne_nil _ _⟩ : OriginalPositivePath21 H i j)
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun core (e x)

#print axioms originalCOSFirstFiltration_agrees_native39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end