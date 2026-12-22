import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordInsertionSites31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordFirstInsertionRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordSecondInsertionRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordThirdInsertionRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordCubicLeftRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordCubicRightRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordFullInsertionRead31

/-! The actual source sum has the six signed sites from the very same
word. Its enumeration is i₁,j₁,whole,i₂,j₂,i₃. Commute only additions,
keeping the signs inside the actual site reads. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

theorem originalQuarticWord_source_read31 {p q r s : ℤ}
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let a : Sigma (J I) := ⟨p,i⟩
    let d : Sigma (J I) := ⟨q,j⟩
    let e : Sigma (J I) := ⟨r,l⟩
    let f : Sigma (J I) := ⟨s,o⟩
    let n := originalShortQuarticBasisDegree31 a d e f
    let T := originalShortQuarticBasisTerms31 A a d e f
    weigh G (insertionBar wgt m (word [a,d,e,f])) =
      into b false (n+1) (T.i1+T.i2+T.i3+T.j1+T.j2) +
        into b false (n+1) (A.s (n+1) (originalShortM4BasisCoefficients31 A a d e f)) := by
  let a : Sigma (J I) := ⟨p,i⟩
  let d : Sigma (J I) := ⟨q,j⟩
  let e : Sigma (J I) := ⟨r,l⟩
  let f : Sigma (J I) := ⟨s,o⟩
  let n := originalShortQuarticBasisDegree31 a d e f
  let g := originalShortQuarticBasisFrame31 a d e f
  let T := originalShortQuarticBasisTerms31 A a d e f
  let L : (SideData.KoszulC b).X (n+1) →ₗ[k] Square.Flat k I := into b false (n+1)
  let full := L (A.s (n+1) (originalShortM4BasisCoefficients31 A a d e f))
  have h₁ : weigh G (insertAt wgt m ([],[a,d],[e,f])) = L T.i1 :=
    originalQuarticWord_insertionFirst_read31 A g i j l o
  have h₂ : weigh G (insertAt wgt m ([a],[d,e],[f])) = L T.i2 :=
    originalQuarticWord_insertionSecond_read31 A g i j l o
  have h₃ : weigh G (insertAt wgt m ([a,d],[e,f],[])) = L T.i3 :=
    originalQuarticWord_insertionThird_read31 A g i j l o
  have hL : weigh G (insertAt wgt m ([],[a,d,e],[f])) = L T.j1 :=
    originalQuarticWord_insertionCubicLeft_read31 A g i j l o
  have hR : weigh G (insertAt wgt m ([a],[d,e,f],[])) = L T.j2 :=
    originalQuarticWord_insertionCubicRight_read31 A g i j l o
  have hFull : weigh G (insertAt wgt m ([],[a,d,e,f],[])) = full :=
    originalQuarticWord_insertionFull_read31 A a d e f
  change weigh G (insertionBar wgt m (word [a,d,e,f])) =
    L (T.i1+T.i2+T.i3+T.j1+T.j2) + full
  calc
    _ = L T.i1 + (L T.j1 + (full + (L T.i2 + (L T.j2 + L T.i3)))) := by
      rw [originalInsertionFour_nonunary31 wgt m (fun _ => rfl) a d e f]
      simp only [map_add,h₁,h₂,h₃,hL,hR,hFull]
    _ = _ := by
      simp only [map_add]
      abel

#print axioms originalQuarticWord_source_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
