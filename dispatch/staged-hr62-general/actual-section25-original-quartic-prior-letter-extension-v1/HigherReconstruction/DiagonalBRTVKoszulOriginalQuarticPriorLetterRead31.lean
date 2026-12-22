import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisThroughThreeCut31

/-! The actual three-letter cutoff does not change the unary action of
the original through-four operator on any finite letter family. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice

open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

theorem originalShortBasisWordMapThroughThree_letter_eq31 (v : Letters k (Sigma (J I))) :
    originalShortBasisWordMapThroughThree31 A (letter v) =
      originalShortBasisWordMapThroughFour31 A (letter v) := by
  have e :
      (originalShortBasisWordMapThroughThree31 A).comp
          (letter : Letters k (Sigma (J I)) →ₗ[k] Words k (Sigma (J I))) =
        (originalShortBasisWordMapThroughFour31 A).comp letter := by
    apply Finsupp.lhom_ext
    intro a r
    have e₁ :
        originalShortBasisWordMapThroughThree31 A (word [a]) =
          originalShortBasisWordMapThroughFour31 A (word [a]) :=
      originalShortBasisWordMapThroughThree_before31 A [a] (by simp)
    simp only [LinearMap.comp_apply, letter_single, map_smul, e₁]
  exact LinearMap.congr_fun e v

#print axioms originalShortBasisWordMapThroughThree_letter_eq31

end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
