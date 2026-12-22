import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalCobDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeSquare21

/-! Transfer the actual checked raw-square interface along the same
relative quotient projection. The only additional input is minimality
of the *exact reindexed* operation table. This module does not claim
that this reindexing preserves the complete old Minimal package. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]
variable {m : Ops K S.labels.Label}
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m))

theorem relativeNormalCobDifferential_square_apply21
    (hm : ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m))
    (y : RelativeNormalBlockAlgebra21 S K) :
    relativeNormalCobDifferential21 S K hd (relativeNormalCobDifferential21 S K hd y) = 0 := by
  have hsurj : Function.Surjective (relativeNormalBlockMk21 S K) :=
    RingQuot.mkAlgHom_surjective K (RelativeNormalBlockRel21 S K)
  obtain ⟨x,rfl⟩ := hsurj y
  let f := rawCobDifferential21 (relativeRawOps21 S m)
  let μ := relativeNormalBlockMk21 S K
  let d := relativeNormalCobDifferential21 S K hd
  have hread (z : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) : d (μ z) = μ (f z) :=
    relativeNormalCobDifferential_mk21 S K hd z
  calc
    _ = d (μ (f x)) := congrArg d (hread x)
    _ = μ (f (f x)) := hread (f x)
    _ = 0 := (congrArg μ (rawCobDifferential_square_apply21 (relativeRawOps21 S m) hm x)).trans
      (map_zero μ)

theorem relativeNormalCobDifferential_square21
    (hm : ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m)) :
    (relativeNormalCobDifferential21 S K hd).comp (relativeNormalCobDifferential21 S K hd) = 0 :=
  LinearMap.ext (relativeNormalCobDifferential_square_apply21 S K hd hm)

#print axioms relativeNormalCobDifferential_square_apply21
#print axioms relativeNormalCobDifferential_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
