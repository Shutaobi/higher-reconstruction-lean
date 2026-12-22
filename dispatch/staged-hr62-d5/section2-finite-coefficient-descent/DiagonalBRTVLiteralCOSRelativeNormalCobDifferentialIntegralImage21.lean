import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalCobDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalDSpanActual21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawMinimal21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawWordDifferentialDegree21

/-! Restrict the actually descended relative differential to the
existing native degree images. The lift comes from the definition
of that image; both the relation-span evidence and the transported
degree proof come from the same original Objectwise table. This
does not assume a direct sum decomposition or compare chains. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
variable {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)

theorem relativeNormalCobActualD_memIntegralImage21 (n : ℤ)
    (z : RelativeNormalBlockAlgebra21 S K)
    (hz : z ∈ relativeNormalIntegralImage21 S K n) :
    relativeNormalCobDifferential21 S K (relativeProjectedRawD_originalSpan21 S K st) z ∈
      relativeNormalIntegralImage21 S K (n+1) := by
  have hz' : z ∈ (rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n).map
      (relativeNormalBlockMk21 S K).toLinearMap := hz
  obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hz'
  have e : relativeNormalBlockMk21 S K x = z := he
  rw [← e, relativeNormalCobDifferential_mk21]
  exact relativeRawProjectedDifferential_degree21 S K (relativeRawOps_minimal21 S st) hx

def relativeNormalCobActualD_onIntegralImage21 (n : ℤ) :
    ↥(relativeNormalIntegralImage21 S K n) →ₗ[K] ↥(relativeNormalIntegralImage21 S K (n+1)) :=
  ((relativeNormalCobDifferential21 S K (relativeProjectedRawD_originalSpan21 S K st)).comp
    (relativeNormalIntegralImage21 S K n).subtype).codRestrict _
      (fun z => relativeNormalCobActualD_memIntegralImage21 S st n z.val z.property)

theorem relativeNormalCobActualD_onIntegralImage_mkVal21 (n : ℤ)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S))
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    (relativeNormalCobActualD_onIntegralImage21 S st n
      ⟨relativeNormalBlockMk21 S K x,relativeNormalIntegralImage_mk21 S K hx⟩).val =
        relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) :=
  relativeNormalCobDifferential_mk21 S K (relativeProjectedRawD_originalSpan21 S K st) x

#print axioms relativeNormalCobActualD_memIntegralImage21
#print axioms relativeNormalCobActualD_onIntegralImage21
#print axioms relativeNormalCobActualD_onIntegralImage_mkVal21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
