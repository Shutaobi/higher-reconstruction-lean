import HigherReconstruction.PaperJoins.Sec025COSTrueVertexCoproductTwoReads
import HigherReconstruction.PaperJoins.Sec025COSExternalTrueReducedCoalgebraTwoRead

/-! Suffix after actual yielded vertex coproduct, genuine positive readers,
and actualCOSTwoCogenerators_expand21. No uncoloured coalgebra comparison
is a premise: the only coproduct equation is on the real middle-object sum. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation
open scoped Classical TensorProduct DirectSum
variable {k A B O : Type} [Field k]

theorem actualCOS_original_typed_coproduct_supplies_two_read21
    (H : Incidence A O) (G : Incidence B O) (F : List A → Letters k B)
    (rho : ∀ i j, ActualPositiveHom21 k H i j →ₗ[k] ActualPositiveHom21 k G i j)
    (first : ∀ i j v, corestrict (originalPositiveIntoWords21 k G i j (rho i j v)) =
      taylor F (originalPositiveIntoWords21 k H i j v))
    (coprod : ∀ i j, (actualCOSColoredCoproduct21 k G i j).comp (rho i j) =
      (actualCOSColoredCutMap21 H G rho i j).comp (actualCOSColoredCoproduct21 k H i j))
    (i j : O) (v : ActualPositiveHom21 k H i j) :
    actualCOSTwoCogenerators21 k B (originalPositiveIntoWords21 k G i j (rho i j v)) =
      actualCOSTwoCogenerators21 k B (expand F (originalPositiveIntoWords21 k H i j v)) := by
  let P : Words k B →ₗ[k] Letters k B := corestrict
  let gR := fun i j => P.comp (originalPositiveIntoWords21 k G i j)
  let hR := fun i j => (taylor F).comp (originalPositiveIntoWords21 k H i j)
  have natural : (fun i j => (gR i j).comp (rho i j)) = hR := by
    funext i j
    apply LinearMap.ext
    intro z
    exact first i j z
  have p0 : P (1 : Words k B) = 0 := corestrict_word (k:=k) ([] : List B)
  have f0 : taylor F (1 : Words k A) = 0 := taylor_word F []
  calc
    actualCOSTwoCogenerators21 k B (originalPositiveIntoWords21 k G i j (rho i j v)) =
        actualCOSColoredCutRead21 G gR i j (actualCOSColoredCoproduct21 k G i j (rho i j v)) :=
      (LinearMap.congr_fun (actualCOSColoredCoproduct_read21 G P p0 i j) (rho i j v)).symm
    _ = actualCOSColoredCutRead21 G gR i j
          (actualCOSColoredCutMap21 H G rho i j (actualCOSColoredCoproduct21 k H i j v)) :=
      congrArg (actualCOSColoredCutRead21 G gR i j) (LinearMap.congr_fun (coprod i j) v)
    _ = actualCOSColoredCutRead21 H (fun i j => (gR i j).comp (rho i j)) i j
          (actualCOSColoredCoproduct21 k H i j v) :=
      LinearMap.congr_fun (actualCOSColoredCutRead_map21 H G rho gR i j) _
    _ = actualCOSColoredCutRead21 H hR i j (actualCOSColoredCoproduct21 k H i j v) := by rw [natural]
    _ = TensorProduct.map (taylor F) (taylor F) (deconcat (originalPositiveIntoWords21 k H i j v)) :=
      LinearMap.congr_fun (actualCOSColoredCoproduct_read21 H (taylor F) f0 i j) v
    _ = _ := (actualCOSTwoCogenerators_expand21 F _).symm

#print axioms actualCOS_original_typed_coproduct_supplies_two_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end