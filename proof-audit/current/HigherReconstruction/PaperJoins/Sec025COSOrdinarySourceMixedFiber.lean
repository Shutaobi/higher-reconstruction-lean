import HigherReconstruction.PaperJoins.Sec025OriginalCOSHomCoordinates
import HigherReconstruction.PaperJoins.Sec025COSOriginalInsertionCutSigns

/-! Source side of COS 2024 (1.1). This produces the ordinary operation
in the *original* endpoint Hom and recovers every coefficient of W.m.
It does not invent an A∞ interface or assume any theorem of COS. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical

variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A}

private theorem include_original_endpoint_row21 (W : Objectwise H g u m)
    {i j : O} {w : List A} (path : H.Path i j w) :
    mixed H i j (restrictRow H i j (m w)) = m w := by
  classical
  change Finsupp.mapDomain (Subtype.val : HomLabel H i j → A) (restrictRow H i j (m w)) = m w
  ext a
  by_cases ha : a ∈ Set.range (Subtype.val : HomLabel H i j → A)
  · obtain ⟨b,rfl⟩ := ha
    exact Finsupp.mapDomain_apply Subtype.val_injective (restrictRow H i j (m w)) b
  · rw [Finsupp.mapDomain_notin_range _ _ ha]
    exact (Finsupp.notMem_support_iff.mp (fun hb =>
      ha ⟨⟨a, W.typed path a hb⟩,rfl⟩)).symm

private def actualOriginalOutputFiber21 (W : Objectwise H g u m)
    (i j : O) (w : List A) :
    (zeroCode k (labels H g i j)).X (degree g w + 2) := by
  refine ⟨restrictRow H i j (m w), (Finsupp.mem_supported k _).mpr ?_⟩
  intro a ha
  have hv : (restrictRow H i j (m w)) a ≠ 0 := Finsupp.mem_support_iff.mp ha
  change (m w) a.val ≠ 0 at hv
  have source : a.val ∈ (m w).support := Finsupp.mem_support_iff.mpr hv
  have hg := W.minimal.grade w a.val source
  change g a.val = (degree g w + 2) - 1
  omega

/-- On unsuspended inputs the degree is Σ(g a + 1) + (2−r) = G(w)+2.
The displayed sign converts the ordinary operation to its native row. -/
def actualOrdinaryCOSSourceOp21 (W : Objectwise H g u m)
    {i j : O} (w : List A) (_ : H.Path i j w) :
    (zeroCode k (labels H g i j)).X (degree g w + 2) :=
  koszulSign k (cosDesuspGamma21 g w) • actualOriginalOutputFiber21 W i j w

/-- Zero or projection onto another diagonal would not satisfy this
identity; the fixed endpoint block contains the entire actual mixed row. -/
theorem actualOrdinaryCOSSourceOp_coordinates21 (W : Objectwise H g u m)
    {i j : O} (w : List A) (path : H.Path i j w) :
    mixed H i j (actualOrdinaryCOSSourceOp21 W w path).val =
       koszulSign k (cosDesuspGamma21 g w) • m w := by
  change mixed H i j (koszulSign k (cosDesuspGamma21 g w) • restrictRow H i j (m w)) = _
  rw [map_smul,include_original_endpoint_row21 W path]

#print axioms actualOrdinaryCOSSourceOp_coordinates21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end