import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31

/-! The exact signed change of the native defect once the two quadratic
evaluations on the same word agree. This is additive bookkeeping only;
it does not set either error or either source square to zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap
universe u
variable {k A : Type u} [Field k]

theorem originalPlusTransfer_defectDelta_ofQuadraticSame31
    (X : HigherReconstruction.HHPrimitive.COS.AlgebraDG k) (g : A → ℤ)
    (m' m : List A → Letters k A) (F' F : Words k A →ₗ[k] X.T) (w : List A)
    (same : DGSide.quadratic g F' (word w) = DGSide.quadratic g F (word w)) :
    originalPlusTransferDefect31 X g m' F' (word w) =
      X.d (F' (word w) - F (word w)) + originalPlusTransferDefect31 X g m F (word w) -
        (F' (insertionBar g m' (word w)) - F (insertionBar g m (word w))) := by
  simp only [originalPlusTransferDefect31,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.comp_apply,map_sub,same]
  abel

#print axioms originalPlusTransfer_defectDelta_ofQuadraticSame31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
