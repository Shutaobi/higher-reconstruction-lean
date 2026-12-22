import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalDSpanActual21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalParity21V3
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockMkRepresentative21

/-! Preserve zero in the actual original μ under the actual raw
derivative. The three raw entries stay compatible through the native
RingQuot.Rel operations. Only its local Quot eliminator is needed
to compare the raw representatives; no relative differential on Q
or separate graded/corner codomain is imposed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeProjectedRawNormalizer_eq_ofRingQuotRel21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RingQuot.Rel (RelativeNormalBlockRel21 S K) x y) :
    relativeNormalBlockMk21 S K x = relativeNormalBlockMk21 S K y ∧
      relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) x) =
        relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) y) ∧
      relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) =
        relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) y) := by
  induction h with
  | of r =>
    exact ⟨relativeNormalBlockMk_rel21 S K r, relativeProjectedRawParity_respectsRel21 S K r,
      relativeProjectedRawD_respectsRel_actual21 S K st r⟩
  | add_left _ ih =>
    obtain ⟨hμ,hσ,hd⟩ := ih
    exact ⟨by simp only [map_add, hμ], by simp only [map_add, hσ], by simp only [map_add, hd]⟩
  | mul_left _ ih =>
    obtain ⟨hμ,hσ,hd⟩ := ih
    refine ⟨by simp only [map_mul, hμ], by simp only [map_mul, hσ], ?_⟩
    simp only [rawCobDifferential_leibniz21, map_add, map_mul, hd, hσ]
  | mul_right _ ih =>
    obtain ⟨hμ,hσ,hd⟩ := ih
    refine ⟨by simp only [map_mul, hμ], by simp only [map_mul, hσ], ?_⟩
    simp only [rawCobDifferential_leibniz21, map_add, map_mul, hμ, hd]

theorem relativeProjectedRawD_muZero21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S))
    (hx : relativeNormalBlockMk21 S K x = 0) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) = 0 := by
  let μ := relativeNormalBlockMk21 S K
  let d := rawCobDifferential21 (relativeRawOps21 S m)
  let R := RingQuot.Rel (RelativeNormalBlockRel21 S K)
  let F : Quot R → RelativeNormalBlockAlgebra21 S K :=
    Quot.lift (fun u => μ (d u))
      (fun _ _ r => (relativeProjectedRawNormalizer_eq_ofRingQuotRel21 S st r).2.2)
  have hm : μ x = μ 0 := hx.trans (map_zero μ).symm
  have hq : Quot.mk R x = Quot.mk R 0 :=
    (relativeNormalBlockMk_toQuot21 S K x).symm.trans
      ((congrArg (fun z : RelativeNormalBlockAlgebra21 S K => z.toQuot) hm).trans
        (relativeNormalBlockMk_toQuot21 S K 0))
  calc
    μ (d x) = F (Quot.mk R x) := rfl
    _ = F (Quot.mk R 0) := congrArg F hq
    _ = μ (d 0) := rfl
    _ = 0 := by simp only [map_zero]

#print axioms relativeProjectedRawNormalizer_eq_ofRingQuotRel21
#print axioms relativeProjectedRawD_muZero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
