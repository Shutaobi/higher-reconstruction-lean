import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeF1FixedGradeInjective31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31

/-! Apply fixed-fibre injection to the actual cutoff operator, using
only its singleton read. In suspended degree j, the native cochain
degree used by the section and projection is j+1. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 90000

theorem originalShortBasisF1_letter_injectiveFixedSuspension31 (j : ℤ)
    {x y : Letters k (Sigma (J I))}
    (hx : ∀ a ∈ x.support, susp (J I) a = j)
    (hy : ∀ a ∈ y.support, susp (J I) a = j)
    (he : F (BarTriangular.letter x) = F (BarTriangular.letter y)) :
    x = y := by
  have hc (a : Sigma (J I)) (h : susp (J I) a = j) : a.1 = j+1 := by
    change a.1-1=j at h
    omega
  exact originalKoszulNativeF1_letter_injectiveFixedGrade31 A F
    (fun n i => originalShortBasisWordMap_read31 A [⟨n,i⟩])
    (j+1) (fun a ha => hc a (hx a ha)) (fun a ha => hc a (hy a ha)) he

#print axioms originalShortBasisF1_letter_injectiveFixedSuspension31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
