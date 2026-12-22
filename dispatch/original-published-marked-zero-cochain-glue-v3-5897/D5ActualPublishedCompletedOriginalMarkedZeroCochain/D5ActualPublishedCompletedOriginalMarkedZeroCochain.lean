import D5ActualPublishedCompletedOriginalMarkedMatrixActualFace
import D5ActualCechDegreeZeroFaceEquality

/-! The same pulled original marked matrices form a closed cochain
on the actual published completed six-chart End row. Closure is
proved using both true restrictions into every original pair. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
variable (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))

private theorem publishedCompletedMarkedIntersection_nonempty {n : ℕ}
    (s : Intersection 6 n) : s.val.Nonempty := by
  apply Finset.card_pos.mp
  have hs : s.val.card = n + 1 := s.property
  omega

def nativeD5PublishedCompletedOriginalMarkedZeroCochain :
    Slots (NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T) 0 :=
  fun s => nativeD5PublishedCompletedOriginalMarkedMatrixOnFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
    s.val (publishedCompletedMarkedIntersection_nonempty s)

theorem nativeD5PublishedCompletedOriginalMarkedZeroCochain_closed
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    letI : ∀ s, Module (Surface c) (NativeActualCechEndSlot A T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection A s) T
    let P := nativeD5PublishedCompletedCechFaces K c i hi T point
    let v := nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
    delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0 := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  letI : ∀ s, Module (Surface c) (NativeActualCechEndSlot A T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection A s) T
  let P := nativeD5PublishedCompletedCechFaces K c i hi T point
  let R := P.nonemptyRestrictions a
  let E := nativeD5PublishedCompletedOriginalMarkedMatrixOnFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
  let v := nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
  refine (deltaZero_iff_equalActualFaces R.asStrict.edges v).mpr ?_
  intro s leftFace rightFace
  have read (k : Face s.val) :
      R.asStrict.edges s.val k (v (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s k)) =
        E s.val (publishedCompletedMarkedIntersection_nonempty s) := by
    let t := HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s k
    let ht := publishedCompletedMarkedIntersection_nonempty t
    let hs := publishedCompletedMarkedIntersection_nonempty s
    let h : t.val ⊆ s.val := Finset.erase_subset k.val s.val
    exact (R.original_delta_only_nonempty 0 v s k).trans
      (nativeD5PublishedCompletedOriginalMarkedMatrix_actual_face K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ point ht hs h)
  exact (read leftFace).trans (read rightFace).symm

#print axioms nativeD5PublishedCompletedOriginalMarkedZeroCochain_closed
end HigherReconstruction.D5ActualAffine
end
