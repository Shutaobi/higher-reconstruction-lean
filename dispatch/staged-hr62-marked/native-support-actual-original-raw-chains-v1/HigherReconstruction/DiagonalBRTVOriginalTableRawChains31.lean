import HigherReconstruction.DiagonalBRTVOriginalTableRawCat31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDerivation31
import HigherReconstruction.HHBarCharBiModule

/-! The raw Chains of the original table, conditional only on the
specified same-arrow raw Dist. In particular the exact original
outgoing degree, not the incoming grade, controls the Leibniz sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

private theorem actualTableRawSumCat_internal31 (dist : actualTableRawSumDistType31 T)
    (A B : S) :
    letI := actualTableRawSumCatEnriched31 T dist
    DirectSum.IsInternal ((actualTableRawSumCat31 T dist).space k A B) := by
  letI := actualTableRawSumCatEnriched31 T dist
  have e : (actualTableRawSumCat31 T dist).space k A B = actualTableRawSumGrade31 T A B :=
    funext (actualTableRawSumCat_space31 T dist A B)
  rw [e]
  exact actualTableRawSumGrade_internal31 T A B

def actualTableRawChains31 (dist : actualTableRawSumDistType31 T) :
    HigherReconstruction.Periodic.Cat.Chains k S where
  raw := actualTableRawSumCat31 T dist
  lin := actualTableRawSumCatEnriched31 T dist
  d := actualTableRawSumD31 T
  internal := actualTableRawSumCat_internal31 T dist
  zero a := actualTableRawSumD_square31 T _ _ a
  shift ha := actualTableRawSumD_shift31 T _ _ _ _ ha
  unit := actualTableRawSumId_closed31 T
  leibniz a b hb := by
    simpa only [actualTableRawSumCat31,DiagonalBar.twist_as_sign] using
      actualTableRawSumD_mul_homogeneous_out31 T b hb a

#print axioms actualTableRawChains31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
