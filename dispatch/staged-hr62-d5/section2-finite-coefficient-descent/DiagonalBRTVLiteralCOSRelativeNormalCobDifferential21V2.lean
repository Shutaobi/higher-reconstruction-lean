import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalCobUpper21

/-! Extract the actual linear map on the same relative RingQuot. Its
existence is equivalent to the original relation-span check. This
does not assert an identification of any span with the ring kernel,
a square-zero result, or a homological degree statement. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]
variable {m : Ops K S.labels.Label}
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m))

def relativeNormalCobDifferential21 :
    RelativeNormalBlockAlgebra21 S K →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
  (cosUpperOff21 K _).comp (relativeNormalCobUpperEval21 S K hd).toLinearMap

theorem relativeNormalCobDifferential_mk21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalCobDifferential21 S K hd (relativeNormalBlockMk21 S K x) =
      relativeProjectedRawDLinear21 S K m x := by
  change cosUpperOff21 K _ (relativeNormalCobUpperEval21 S K hd (relativeNormalBlockMk21 S K x)) =
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x)
  rw [relativeNormalCobUpperEval_mk21,relativeProjectedRawUpper_off21]

theorem relativeNormalCobDifferential_comp_mk21 :
    (relativeNormalCobDifferential21 S K hd).comp (relativeNormalBlockMk21 S K).toLinearMap =
      relativeProjectedRawDLinear21 S K m :=
  LinearMap.ext (relativeNormalCobDifferential_mk21 S K hd)

include hd in
theorem relativeProjectedRawD_kills_actualKer21 {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ RingHom.ker (relativeNormalBlockMk21 S K).toRingHom) :
    relativeProjectedRawDLinear21 S K m x = 0 := by
  have hz : relativeNormalBlockMk21 S K x = 0 := RingHom.mem_ker.mp hx
  rw [← relativeNormalCobDifferential_mk21 S K hd x,hz,map_zero]

theorem relativeNormalCobDifferential_unique21
    (f : RelativeNormalBlockAlgebra21 S K →ₗ[K] RelativeNormalBlockAlgebra21 S K)
    (hf : f.comp (relativeNormalBlockMk21 S K).toLinearMap = relativeProjectedRawDLinear21 S K m) :
    f = relativeNormalCobDifferential21 S K hd := by
  have hsurj : Function.Surjective (relativeNormalBlockMk21 S K) :=
    RingQuot.mkAlgHom_surjective K (RelativeNormalBlockRel21 S K)
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := hsurj z
  exact (LinearMap.congr_fun hf x).trans (relativeNormalCobDifferential_mk21 S K hd x).symm

theorem relativeProjectedRawD_descends_iff21 (m : Ops K S.labels.Label) :
    relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m) ↔
      ∃ f : RelativeNormalBlockAlgebra21 S K →ₗ[K] RelativeNormalBlockAlgebra21 S K,
        f.comp (relativeNormalBlockMk21 S K).toLinearMap = relativeProjectedRawDLinear21 S K m := by
  constructor
  · intro h
    exact ⟨relativeNormalCobDifferential21 S K h, relativeNormalCobDifferential_comp_mk21 S K h⟩
  · rintro ⟨f,hf⟩
    apply (relativeNormalRelationSpan_le_ker_iff21 S K (relativeProjectedRawDLinear21 S K m)).2
    intro x y r
    exact (LinearMap.congr_fun hf x).symm.trans
      ((congrArg f (relativeNormalBlockMk_rel21 S K r)).trans (LinearMap.congr_fun hf y))

#print axioms relativeNormalCobDifferential21
#print axioms relativeNormalCobDifferential_mk21
#print axioms relativeNormalCobDifferential_comp_mk21
#print axioms relativeProjectedRawD_kills_actualKer21
#print axioms relativeNormalCobDifferential_unique21
#print axioms relativeProjectedRawD_descends_iff21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
