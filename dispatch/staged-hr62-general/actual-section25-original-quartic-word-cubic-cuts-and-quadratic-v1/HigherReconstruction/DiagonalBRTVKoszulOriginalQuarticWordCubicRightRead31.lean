import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicWeightedPairs31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31

/-! The original 1+3 source insertion read from the same
short-word map, including the actual first-letter prefix sign. -/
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

theorem originalQuarticWord_insertionCubicRight_read31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let T := actualKoszulQuarticWordTerms31 A g
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
    weigh G (insertAt wgt m ([⟨p,i⟩],[⟨q,j⟩,⟨r,l⟩,⟨s,o⟩],[])) =
      into b false (n+1) T.j2 := by
  have eyz := g.yz
  have ezw := g.zw
  have er := g.yzw
  have ht := g.total
  have er' : q+(g.l+1)=(g.c+1)+1 := by omega
  have hjR : p+(g.c+1)=(n+1)+1 := by omega
  let myzw := koszulTransferM331 A eyz ezw er er' (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
  let c : k := koszulSign k (p-1)
  have hp : degree wgt [⟨p,i⟩] = p-1 := by simp [degree,susp]
  have hm : m [⟨q,j⟩,⟨r,l⟩,⟨s,o⟩] = koszulCoordinateLetters31 (g.c+1) myzw :=
    (originalShortM3Basis_read31 A eyz ezw er er' j l o).trans rfl
  have hRead := koszulWeighCoordinateRightPair31 A G hjR i myzw
    (fun a => originalShortBasisFlat_binary31 A hjR i a)
  let F := koszulTransferF231 A hjR (Pi.single i 1) myzw
  calc
    _ = c • into b false (n+1) F := by
      rw [insertAt,map_smul,hp,hm,word_nil,mul_one,hRead]
    _ = _ := ((into b false (n+1)).map_smul c F).symm

#print axioms originalQuarticWord_insertionCubicRight_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
