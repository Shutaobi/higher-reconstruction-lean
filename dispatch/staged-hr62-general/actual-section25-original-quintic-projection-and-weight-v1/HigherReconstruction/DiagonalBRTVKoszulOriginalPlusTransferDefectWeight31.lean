import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31

/-! The differential, quadratic term and same-source composition in
the curved defect each have the same actual integer weight two.
No assumption is made on short rows or the square. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.HHBarMap
  HigherReconstruction.HHPrimitive.COS.Back
universe u
variable {k A : Type u} [Field k]
  (X : HigherReconstruction.HHPrimitive.COS.AlgebraDG k) (g : A → ℤ)
  (m : List A → Letters k A) (F : Words k A →ₗ[k] X.T)

theorem originalPlusTransferDefect_weight31 (hF : Weight X g 1 F)
    (hB : ∀ w, insertionBar g m (word w) ∈ BarTriangular.Homogeneous k g (degree g w+1)) :
    Weight X g 2 (originalPlusTransferDefect31 X g m F) := by
  intro w
  have e : (degree g w+1)+1 = degree g w+2 := by omega
  have hd := X.valid.shift (hF w)
  rw [e] at hd
  have hb := weight_vec X g F hF (hB w)
  rw [e] at hb
  have hq : DGSide.quadratic g F (word w) ∈ X.W (degree g w+2) := by
    change combine X (F.comp (parity g)) F (word w) ∈ X.W (degree g w+(1+1))
    exact weight_combine X g (F.comp (parity g)) F (weight_parity X g F hF) hF w
  change X.d (F (word w)) + DGSide.quadratic g F (word w) -
    F (insertionBar g m (word w)) ∈ X.W (degree g w+2)
  exact Submodule.sub_mem _ (Submodule.add_mem _ hd hq) hb

#print axioms originalPlusTransferDefect_weight31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
