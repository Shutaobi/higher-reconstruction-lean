import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordSourceSum31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordQuadraticRead31

/-! On the very same word, subtract the proper source insertions
to obtain the original B₄; the additional full m₄ insertion has
the same negative sign in the total Taylor defect. -/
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

theorem originalQuarticWord_FlatDefect_read31 {p q r s : ℤ}
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let a : Sigma (J I) := ⟨p,i⟩
    let d : Sigma (J I) := ⟨q,j⟩
    let e : Sigma (J I) := ⟨r,l⟩
    let f : Sigma (J I) := ⟨s,o⟩
    let n := originalShortQuarticBasisDegree31 a d e f
    let T := originalShortQuarticBasisTerms31 A a d e f
    quadratic wgt G [a,d,e,f] - weigh G (insertionBar wgt m (word [a,d,e,f])) =
      into b false (n+1) T.defect -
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
  have hQ : quadratic wgt G [a,d,e,f] = L (T.q13+T.q22+T.q31) :=
    originalQuarticWord_quadratic_read31 A g i j l o
  have hS : weigh G (insertionBar wgt m (word [a,d,e,f])) =
      L (T.i1+T.i2+T.i3+T.j1+T.j2) + full :=
    originalQuarticWord_source_read31 A i j l o
  change quadratic wgt G [a,d,e,f] - weigh G (insertionBar wgt m (word [a,d,e,f])) =
    L T.defect - full
  calc
    _ = L (T.q13+T.q22+T.q31) - (L (T.i1+T.i2+T.i3+T.j1+T.j2) + full) := by
      rw [hQ,hS]
    _ = _ := by
      simp only [KoszulQuarticWordTerms31.defect,map_sub]
      abel

#print axioms originalQuarticWord_FlatDefect_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
