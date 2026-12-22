import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalDGeneratorCheck21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedEndpointD21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedOffD21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedHighUnitAssembly21

/-! Actual supply of the relation-span check, using the same on-path,
off-path, and high-unit proofs. No ring quotient factorization,
square-zero law, or mixed eta quasi-isomorphism is asserted here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedRawD_respectsRel_actual21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeNormalBlockRel21 S K x y) :
    relativeProjectedRawDLinear21 S K m x = relativeProjectedRawDLinear21 S K m y := by
  refine relativeProjectedRawD_respectsRel_ofGenerators21 S K st ?_ ?_ ?_ h
  · intro i j b hp
    exact relativeProjectedRawD_oldBlock_endpoints21 S K st i j b hp
  · intro b hp
    have hb := relativeProjected_offBlockRawD21 S K st b.val hp
    rw [bareCobOneBlock21,dif_neg b.property] at hb
    exact hb
  · intro i b hu hl
    have hz : (relativeNormalBlockMk21 S K).toRingHom
        (rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b)) = 0 :=
      RingHom.mem_ker.mp (relativeNormalBlock_highBoundary_memKer21 S K st i b hu hl)
    exact hz

theorem relativeProjectedRawD_originalSpan21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) :
    relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m) :=
  (relativeNormalRelationSpan_le_ker_iff21 S K (relativeProjectedRawDLinear21 S K m)).2
    (fun _ _ h => relativeProjectedRawD_respectsRel_actual21 S K st h)

#print axioms relativeProjectedRawD_respectsRel_actual21
#print axioms relativeProjectedRawD_originalSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
