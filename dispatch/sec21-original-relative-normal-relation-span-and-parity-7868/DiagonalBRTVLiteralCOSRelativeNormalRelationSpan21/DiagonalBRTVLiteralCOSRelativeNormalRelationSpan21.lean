import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! The exact K-linear span of differences of the six original ordinary
relative relations. This span alone is not identified with the kernel
of the ring quotient; two-sided multiples are a separate condition. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeNormalRelationDifferences21 : Set (RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :=
  {r | ∃ x y, RelativeNormalBlockRel21 S K x y ∧ r = x-y}

def relativeNormalRelationSpan21 : Submodule K (RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :=
  Submodule.span K (relativeNormalRelationDifferences21 S K)

theorem relativeNormalRelationSpan_le_ker_iff21 {M : Type*} [AddCommGroup M] [Module K M]
    (f : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K] M) :
    relativeNormalRelationSpan21 S K ≤ LinearMap.ker f ↔
      ∀ x y, RelativeNormalBlockRel21 S K x y → f x = f y := by
  constructor
  · intro h x y hr
    have hm : x-y ∈ relativeNormalRelationSpan21 S K :=
      Submodule.subset_span ⟨x,y,hr,rfl⟩
    have hz := LinearMap.mem_ker.mp (h hm)
    exact sub_eq_zero.mp ((map_sub f x y).symm.trans hz)
  · intro h
    apply Submodule.span_le.mpr
    intro z hz
    change ∃ x y, RelativeNormalBlockRel21 S K x y ∧ z = x-y at hz
    obtain ⟨x,y,r,rfl⟩ := hz
    exact LinearMap.mem_ker.mpr (by rw [map_sub, h x y r, sub_self])

theorem relativeNormalRelationSpan_quotient21 :
    relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeNormalBlockMk21 S K).toLinearMap :=
  (relativeNormalRelationSpan_le_ker_iff21 S K _).2
    (fun _ _ r => relativeNormalBlockMk_rel21 S K r)

def relativeProjectedRawDLinear21 (m : Ops K S.labels.Label) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
  (relativeNormalBlockMk21 S K).toLinearMap.comp (rawCobDifferential21 (relativeRawOps21 S m))

theorem relativeProjectedRawD_relationSpan_iff21 (m : Ops K S.labels.Label) :
    relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m) ↔
      ∀ x y, RelativeNormalBlockRel21 S K x y →
        relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) =
          relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) y) :=
  relativeNormalRelationSpan_le_ker_iff21 S K (relativeProjectedRawDLinear21 S K m)

#print axioms relativeNormalRelationSpan_le_ker_iff21
#print axioms relativeNormalRelationSpan_quotient21
#print axioms relativeProjectedRawD_relationSpan_iff21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
