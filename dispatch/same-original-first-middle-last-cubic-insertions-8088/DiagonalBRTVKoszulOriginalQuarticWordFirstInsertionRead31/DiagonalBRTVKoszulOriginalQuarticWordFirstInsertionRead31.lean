import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicFirstWeightedSlot31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31

/-! Exact first proper insertion on the same four-letter basis word.
Its empty prefix has sign one. The weighted input is the literal
projected M₂, not a substitute higher operation. -/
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

theorem originalQuarticWord_insertionFirst_read31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let T := actualKoszulQuarticWordTerms31 A g
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
    weigh G (insertAt wgt m ([],[⟨p,i⟩,⟨q,j⟩],[⟨r,l⟩,⟨s,o⟩])) =
      into b false (n+1) T.i1 := by
  have exy := g.xy
  have ezw := g.zw
  have el := g.xyz
  have ht := g.total
  have hiL : ((g.a+1)+1)+s=((n+1)+1)+1 := by omega
  have hiC : (g.u+1)+(g.l+1)=((n+1)+1)+1 := by omega
  let mxy := koszulTransferM231 A exy (Pi.single i 1) (Pi.single j 1)
  have hp : koszulSign k (degree wgt ([] : List (Sigma (J I)))) = 1 := by simp [degree,koszulSign]
  have hm : m [⟨p,i⟩,⟨q,j⟩] = koszulCoordinateLetters31 (g.u+1) mxy :=
    (originalShortM2Basis_read31 A exy i j).trans
      (koszulProjectedLetters_coordinate31 A exy (Pi.single i 1) (Pi.single j 1))
  have hRead := originalWeighCoordinateFirstTriple31 A G el ezw hiL hiC mxy l o
    (fun a => originalShortBasisFlat_ternary31 A el ezw hiL hiC a l o)
  calc
    _ = into b false (n+1) (koszulTransferF331 A el ezw hiL hiC mxy (Pi.single l 1) (Pi.single o 1)) := by
      rw [insertAt,map_smul,hp,word_nil,one_mul,one_smul,hm,hRead]
    _ = _ := rfl

#print axioms originalQuarticWord_insertionFirst_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
