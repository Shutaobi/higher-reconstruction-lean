import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicWeightedPairs31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31

/-! The original 3+1 source insertion read from the actual
short-word map, with no cubic slot linearity premise: the varying
coefficient enters the already verified binary Taylor map. -/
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

theorem originalQuarticWord_insertionCubicLeft_read31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let T := actualKoszulQuarticWordTerms31 A g
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
    weigh G (insertAt wgt m ([],[⟨p,i⟩,⟨q,j⟩,⟨r,l⟩],[⟨s,o⟩])) =
      into b false (n+1) T.j1 := by
  have exy := g.xy
  have eyz := g.yz
  have el := g.xyz
  have ht := g.total
  have el' : p+(g.v+1)=(g.a+1)+1 := by omega
  have hjL : (g.a+1)+s=(n+1)+1 := by omega
  let mxyz := koszulTransferM331 A exy eyz el el' (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)
  have hp : koszulSign k (degree wgt ([] : List (Sigma (J I)))) = 1 := by simp [degree,koszulSign]
  have hm : m [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩] = koszulCoordinateLetters31 (g.a+1) mxyz :=
    (originalShortM3Basis_read31 A exy eyz el el' i j l).trans rfl
  have hRead := koszulWeighCoordinateLeftPair31 A G hjL mxyz o
    (fun a => originalShortBasisFlat_binary31 A hjL a o)
  calc
    _ = into b false (n+1) (koszulTransferF231 A hjL mxyz (Pi.single o 1)) := by
      rw [insertAt,map_smul,hp,word_nil,one_mul,one_smul,hm,hRead]
    _ = _ := rfl

#print axioms originalQuarticWord_insertionCubicLeft_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
