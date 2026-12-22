import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicThirdWeightedSlot31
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

theorem originalQuarticWord_insertionThird_read31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let T := actualKoszulQuarticWordTerms31 A g
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
    weigh G (insertAt wgt m ([⟨p,i⟩,⟨q,j⟩],[⟨r,l⟩,⟨s,o⟩],[])) =
      into b false (n+1) T.i3 := by
  have exy := g.xy
  have eyz := g.yz
  have ezw := g.zw
  have er := g.yzw
  have ht := g.total
  have er' : q+(g.l+1)=(g.c+1)+1 := by omega
  have hiC : (g.u+1)+(g.l+1)=((n+1)+1)+1 := by omega
  have hiR : p+((g.c+1)+1)=((n+1)+1)+1 := by omega
  let mzw := koszulTransferM231 A ezw (Pi.single l 1) (Pi.single o 1)
  let c : k := koszulSign k ((p-1)+(q-1))
  have hp : degree wgt [⟨p,i⟩,⟨q,j⟩] = (p-1)+(q-1) := by simp [degree,susp]
  have hm : m [⟨r,l⟩,⟨s,o⟩] = koszulCoordinateLetters31 (g.l+1) mzw :=
    (originalShortM2Basis_read31 A ezw l o).trans
      (koszulProjectedLetters_coordinate31 A ezw (Pi.single l 1) (Pi.single o 1))
  have hRead := originalWeighCoordinateThirdTriple31 A G exy er' hiC hiR i j mzw
    (fun a => originalShortBasisFlat_ternary31 A exy er' hiC hiR i j a)
  let F := koszulTransferF331 A exy er' hiC hiR (Pi.single i 1) (Pi.single j 1) mzw
  calc
    _ = c • into b false (n+1) F := by
      rw [insertAt,map_smul,hp,hm,word_nil,mul_one,hRead]
    _ = _ := ((into b false (n+1)).map_smul c F).symm

#print axioms originalQuarticWord_insertionThird_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
