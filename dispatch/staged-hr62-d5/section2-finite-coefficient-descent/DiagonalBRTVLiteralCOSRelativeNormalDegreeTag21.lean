import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawDegreeTagHomogeneous21

/-! The same ordinary relative RingQuot inherits the finite integer tags.
Both sides of each generating relation are in one common raw integer degree
and have the same actual μ-coefficient. This uses the RingQuot lift, not
any description of its kernel as a bare linear span. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawDegreeTag_respectsRel21 {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (r : RelativeNormalBlockRel21 S K x y) :
    relativeRawDegreeTag21 S K x = relativeRawDegreeTag21 S K y := by
  obtain ⟨n,hx,hy⟩ := relativeNormalBlockRel_integral21 S K r
  calc
    _ = AddMonoidAlgebra.single n (relativeNormalBlockMk21 S K x) :=
      relativeRawDegreeTag_homogeneous21 S K hx
    _ = AddMonoidAlgebra.single n (relativeNormalBlockMk21 S K y) :=
      congrArg (AddMonoidAlgebra.single n) (relativeNormalBlockMk_rel21 S K r)
    _ = _ := (relativeRawDegreeTag_homogeneous21 S K hy).symm

def relativeNormalDegreeTag21 :
    RelativeNormalBlockAlgebra21 S K →ₐ[K] RelativeNormalDegreeCoeffs21 S K :=
  RingQuot.liftAlgHom K ⟨relativeRawDegreeTag21 S K, fun _ _ r => relativeRawDegreeTag_respectsRel21 S K r⟩

theorem relativeNormalDegreeTag_mk21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalDegreeTag21 S K (relativeNormalBlockMk21 S K x) = relativeRawDegreeTag21 S K x := by
  change relativeNormalDegreeTag21 S K (RingQuot.mkAlgHom K (RelativeNormalBlockRel21 S K) x) = _
  rw [relativeNormalDegreeTag21,RingQuot.liftAlgHom_mkAlgHom_apply]

theorem relativeNormalDegreeTag_mk_homogeneous21 {n : ℤ}
    {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    relativeNormalDegreeTag21 S K (relativeNormalBlockMk21 S K x) =
      AddMonoidAlgebra.single n (relativeNormalBlockMk21 S K x) :=
  (relativeNormalDegreeTag_mk21 S K x).trans (relativeRawDegreeTag_homogeneous21 S K hx)

#print axioms relativeRawDegreeTag_respectsRel21
#print axioms relativeNormalDegreeTag21
#print axioms relativeNormalDegreeTag_mk21
#print axioms relativeNormalDegreeTag_mk_homogeneous21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
