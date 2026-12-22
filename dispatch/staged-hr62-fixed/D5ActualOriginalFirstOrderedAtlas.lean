import HROriginalKMSixArcInverseAtlas
import D5ActualCechPullbackSameOpenFixture

/-! The same actual old and first arc charts, in the single Fin 6
ordering used by the signed Čech rows. Index zero is the native
sixth chart and successor i is the native residual chart i. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcInverseAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcToOld
universe u

def nativeD5SixChartIndex : Fin 6 ≃ Option (Fin 5) where
  toFun := Fin.cases none some
  invFun := fun i => i.elim 0 Fin.succ
  left_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv := by
    intro i
    cases i <;> rfl

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalSixChartOpen (a : Option (Fin 5)) : IsOpenImmersion (originalSixChartOpen K a) := by
  cases a with
  | none => exact literalSixChartIncl_open K none
  | some i => exact literalSixChartIncl_open K (some i)

def nativeD5OriginalSixOrderedAtlas : Fin 6 → (literalSixChartScheme K).Opens :=
  fun i => by
    letI := nativeD5OriginalSixChartOpen K (nativeD5SixChartIndex i)
    exact (originalSixChartOpen K (nativeD5SixChartIndex i)).opensRange

theorem nativeD5OriginalSixOrderedAtlas_cover :
    (⨆ i, nativeD5OriginalSixOrderedAtlas K i) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := literalSixChartCover K x
  obtain ⟨i, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5OriginalSixOrderedAtlas K) i
  change x ∈ Set.range (originalSixChartOpen K (nativeD5SixChartIndex i)).base
  have hx : ∀ a : Option (Fin 5), ∀ z : chart K a,
      (literalSixChartIncl K a).base z ∈ Set.range (originalSixChartOpen K a).base := by
    intro a z
    cases a with
    | none => exact ⟨z, rfl⟩
    | some j => exact ⟨z, rfl⟩
  exact hy ▸ hx _ y

variable (c : K)

def nativeD5ArcSixOrderedAtlas : Fin 6 → (originalSixArcGlued K c).Opens :=
  fun i => by
    letI := originalSixArcIncl_open K c (nativeD5SixChartIndex i)
    exact (originalSixArcIncl K c (nativeD5SixChartIndex i)).opensRange

theorem nativeD5ArcSixOrderedAtlas_inverse (i : Fin 6) :
    nativeD5ArcSixOrderedAtlas K c i =
      nativeActualInverseAtlas (originalSixArcToOld K c) (nativeD5OriginalSixOrderedAtlas K) i := by
  apply SetLike.coe_injective
  exact originalSixArcInverseAtlas_range K c (nativeD5SixChartIndex i)

theorem nativeD5ArcSixOrderedAtlas_cover :
    (⨆ i, nativeD5ArcSixOrderedAtlas K c i) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := originalSixArcCover K c x
  obtain ⟨i, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5ArcSixOrderedAtlas K c) i
  change x ∈ Set.range (originalSixArcIncl K c (nativeD5SixChartIndex i)).base
  exact ⟨y, hy⟩

#print axioms nativeD5SixChartIndex
#print axioms nativeD5OriginalSixOrderedAtlas_cover
#print axioms nativeD5ArcSixOrderedAtlas_inverse
#print axioms nativeD5ArcSixOrderedAtlas_cover
end HigherReconstruction.D5ActualAffine
end
