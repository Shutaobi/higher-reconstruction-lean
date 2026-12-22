import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicSecondWeightedSlot31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31

/-! Read one original source insertion on the identical four-letter
basis word. The right-hand result is the actual 7948 defect field,
not a differently chosen four-ary coefficient. -/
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem originalQuarticWord_insertionSecond_read31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let T := actualKoszulQuarticWordTerms31 A g
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
    weigh G (insertAt wgt m ([⟨p,i⟩],[⟨q,j⟩,⟨r,l⟩],[⟨s,o⟩])) =
      into b false (n+1) T.i2 := by
  have eyz := g.yz
  have er := g.yzw
  have ht := g.total
  have el' : p+(g.v+1)=(g.a+1)+1 := by
    have exy := g.xy
    have exyz := g.xyz
    omega
  have hiL : ((g.a+1)+1)+s=((n+1)+1)+1 := by omega
  have hiR : p+((g.c+1)+1)=((n+1)+1)+1 := by omega
  let myz := koszulTransferM231 A eyz (Pi.single j 1) (Pi.single l 1)
  let c : k := koszulSign k (p-1)
  have hp : degree wgt [⟨p,i⟩] = p-1 := by simp [degree,susp]
  have hm : m [⟨q,j⟩,⟨r,l⟩] = koszulCoordinateLetters31 (g.v+1) myz :=
    (originalShortM2Basis_read31 A eyz j l).trans
      (koszulProjectedLetters_coordinate31 A eyz (Pi.single j 1) (Pi.single l 1))
  have hRead := originalWeighCoordinateSecondTriple31 A G el' er hiL hiR i myz o
    (fun a => originalShortBasisFlat_ternary31 A el' er hiL hiR i a o)
  let F := koszulTransferF331 A el' er hiL hiR (Pi.single i 1) myz (Pi.single o 1)
  calc
    _ = c • into b false (n+1) F := by
      rw [insertAt,map_smul,hp,hm,hRead]
    _ = _ := ((into b false (n+1)).map_smul c F).symm

#print axioms originalQuarticWord_insertionSecond_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
