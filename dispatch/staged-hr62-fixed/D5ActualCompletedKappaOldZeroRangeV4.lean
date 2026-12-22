import D5ActualCompletedKappaIndependentOldZero
import D5ActualIndependentOldZeroCartanCover
import D5ActualClosedOriginPointLift

/-! The projection of the genuine κ scheme to the independent old
Cartan-zero scheme has exactly the inverse image of the fixed old
closed origin as its underlying range. Use its true six affine chart
cover to lift every point in that inverse image. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme
open scoped TensorProduct
open HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualOldOriginRangeChartRing (a : Option (Fin 5)) :
    CommRing (IndependentOldZeroCartanChartRing K a) := by
  letI : Algebra (HROriginalWireBase.Surface K) (OriginalWireZeroCartanRing K) :=
    (originalWireZeroCartanQuotient K).toAlgebra
  letI : Algebra (HROriginalWireBase.Surface K) (originalSixChartRing K a) :=
    (originalSixChartScalar K a).hom.toAlgebra
  exact inferInstanceAs
    (CommRing (OriginalWireZeroCartanRing K ⊗[HROriginalWireBase.Surface K] (originalSixChartRing K a)))

theorem actualCompletedKappaToIndependentOldZero_range :
    Set.range (actualCompletedKappaToIndependentOldZero K c i hi).base =
      (independentOldZeroCartanToBase K).base ⁻¹' Set.range (independentOldZeroClosedOriginPoint K).base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(publishedCompletedFieldFibre_toField K c i hi (residue c)).base y, ?_⟩
    rw [← Scheme.comp_base_apply, ← actualCompletedKappaToIndependentOldZero_reads_base K c i hi,
      Scheme.comp_base_apply]
  · intro hx
    obtain ⟨a, z, hz⟩ := independentOldZeroCartanChart_cover K x
    let E : CommRingCat.{u} :=
      @CommRingCat.of (IndependentOldZeroCartanChartRing K a) (actualOldOriginRangeChartRing K a)
    have repr : ∃ p : CommRingCat.of (OriginalWireZeroCartanRing K) ⟶ E,
        independentOldZeroCartanChartToBase K a = Spec.map p := by
      unfold independentOldZeroCartanChartToBase
      exact ⟨_, rfl⟩
    obtain ⟨p, hp⟩ := repr
    let p₀ : OriginalWireZeroCartanRing K →+* E := p.hom
    have hJ : independentOldZeroCartanChartIncl K a ≫ independentOldZeroCartanToBase K = exactSpecMap p₀ :=
      (independentOldZeroCartanChartIncl_reads_base K a).trans hp
    have hbase : (exactSpecMap p₀).base z ∈ Set.range (independentOldZeroClosedOriginPoint K).base := by
      rw [← hJ, Scheme.comp_base_apply, hz]
      exact hx
    obtain ⟨y, hy⟩ := actualPullback_closedOriginPointLift (E := E) (originalWireZeroOriginRead K)
      (originalWireZeroCartanConstant K) (originalWireZeroOriginRead_constant K) hJ
      (actualCompletedKappa_independentOldZero_isPullback K c i hi) z hbase
    exact ⟨y, hy.trans hz⟩

#print axioms actualCompletedKappaToIndependentOldZero_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
