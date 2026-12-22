import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusInsertionFirstLength31

/-! At the first untreated actual word length the convolution terms
and the shorter source insertion drop out. The only retained term
is precisely the unary action on the source square. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
  HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS.Back
  HigherReconstruction.HHBarMap.DGSide.Lift
  HigherReconstruction.Characteristic.Unfold
universe u
variable {k A : Type u} [Field k] (X : HigherReconstruction.HHPrimitive.COS.AlgebraDG k) (g : A → ℤ)

theorem originalPlusTransfer_firstLength31 (m : List A → Letters k A)
    (F : Words k A →ₗ[k] X.T) (hm : Parity g g 1 m) (hF : Weight X g 1 F)
    (hu : ∀ a, m [a] = 0) (h₀ : F (word []) = 0) (w : List A)
    (lower : Fil w.length (originalPlusTransferDefect31 X g m F)) :
    let B := insertionBar g m
    let E := originalPlusTransferDefect31 X g m F
    X.d (E (word w)) = - F ((B.comp B) (word w)) := by
  let B := insertionBar g m
  let E := originalPlusTransferDefect31 X g m F
  have h := originalPlusTransfer_curvedBianchi31 X g m F hm hF
  change X.d.comp E + E.comp B = combine X (E.comp (parity g)) F -
    combine X F E - F.comp (B.comp B) at h
  have e := LinearMap.congr_fun h (word w)
  have hB : E (B (word w)) = 0 :=
    lower.kill (originalPlusInsertion_mem_short31 g m hu w)
  have hL : combine X (E.comp (parity g)) F (word w) = 0 :=
    conv_top_left (fil_parity g lower) h₀
  have hR : combine X F E (word w) = 0 := conv_top_right h₀ lower
  change X.d (E (word w)) + E (B (word w)) =
    combine X (E.comp (parity g)) F (word w) -
      combine X F E (word w) - F ((B.comp B) (word w)) at e
  rw [hB,hL,hR,add_zero,sub_self,zero_sub] at e
  exact e

#print axioms originalPlusTransfer_firstLength31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
