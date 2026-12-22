import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedRawUpper21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalRelationSpan21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalParity21V3

/-! Conditional actual descent through the generated ring congruence.
The differential condition is exactly the existing linear span of
relation differences, not identification of that span with a kernel.
The two diagonal entries are supplied by the same checked parity and
the original relative quotient map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]
variable {m : Ops K S.labels.Label}

theorem relativeProjectedRawUpper_respectsRel21
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m))
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeNormalBlockRel21 S K x y) :
    relativeProjectedRawUpper21 S K m x = relativeProjectedRawUpper21 S K m y := by
  apply cosUpperEntry_ext21 K (RelativeNormalBlockAlgebra21 S K)
  · simp only [relativeProjectedRawUpper_left21]
    exact relativeProjectedRawParity_respectsRel21 S K h
  · simp only [relativeProjectedRawUpper_off21]
    exact (relativeProjectedRawD_relationSpan_iff21 S K m).mp hd x y h
  · simp only [relativeProjectedRawUpper_right21]
    exact relativeNormalBlockMk_rel21 S K h

def relativeNormalCobUpperEval21
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m)) :
    RelativeNormalBlockAlgebra21 S K →ₐ[K] CosUpper21 K (RelativeNormalBlockAlgebra21 S K) :=
  RingQuot.liftAlgHom K ⟨relativeProjectedRawUpper21 S K m,
    fun _ _ h => relativeProjectedRawUpper_respectsRel21 S K hd h⟩

theorem relativeNormalCobUpperEval_mk21
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m))
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalCobUpperEval21 S K hd (relativeNormalBlockMk21 S K x) =
      relativeProjectedRawUpper21 S K m x := by
  change relativeNormalCobUpperEval21 S K hd (RingQuot.mkAlgHom K (RelativeNormalBlockRel21 S K) x) = _
  rw [relativeNormalCobUpperEval21, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem relativeProjectedRawUpper_congr21
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m))
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : relativeNormalBlockMk21 S K x = relativeNormalBlockMk21 S K y) :
    relativeProjectedRawUpper21 S K m x = relativeProjectedRawUpper21 S K m y :=
  (relativeNormalCobUpperEval_mk21 S K hd x).symm.trans
    ((congrArg (relativeNormalCobUpperEval21 S K hd) h).trans (relativeNormalCobUpperEval_mk21 S K hd y))

#print axioms relativeProjectedRawUpper_respectsRel21
#print axioms relativeNormalCobUpperEval21
#print axioms relativeNormalCobUpperEval_mk21
#print axioms relativeProjectedRawUpper_congr21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
