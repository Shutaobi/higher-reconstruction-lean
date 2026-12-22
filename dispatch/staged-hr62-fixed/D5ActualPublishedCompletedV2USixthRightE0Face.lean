import D5ActualPublishedCompletedCechFaces
import D5ActualLocalFreeColumnFaces

/-! The same original marked right column commutes with the specified
V₂–sixth face of the actual published completed six-chart atlas. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u

private abbrev rightE0V2 : Finset (Fin 6) :=
  {nativeD5SixChartIndex.symm (some (2 : Fin 5))}

private abbrev rightE0V2USixth : Finset (Fin 6) :=
  insert (nativeD5SixChartIndex.symm none) rightE0V2

private theorem rightE0V2_nonempty : rightE0V2.Nonempty :=
  ⟨nativeD5SixChartIndex.symm (some (2 : Fin 5)), Finset.mem_singleton_self _⟩

private theorem rightE0V2_subset : rightE0V2 ⊆ rightE0V2USixth := by
  intro a ha
  exact Finset.mem_insert_of_mem ha

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedV2USixth_rightE0_face
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
    (e₀ : End T) (mark : p ≫ j = e₀)
    (f : NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T rightE0V2) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
    let U := nativeAtlasFiniteIntersection A rightE0V2
    let W := nativeAtlasFiniteIntersection A rightE0V2USixth
    let r := P.face rightE0V2_nonempty rightE0V2_subset
    r.map (f.comp (evalLinear U T e₀)) = (r.map f).comp (evalLinear W T e₀) := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  let U := nativeAtlasFiniteIntersection A rightE0V2
  let W := nativeAtlasFiniteIntersection A rightE0V2USixth
  let h := nativeAtlasFiniteIntersection_subset A rightE0V2_subset
  let r := P.face rightE0V2_nonempty rightE0V2_subset
  change r.map (f.comp (evalLinear U T e₀)) = (r.map f).comp (evalLinear W T e₀)
  have hmark (V : (publishedIndependentCompleted K c i hi).Opens) (a : NativeActualEndOnOpen T V) :
      nativeActualLocalFreeColumn p V (nativeActualLocalFreeColumnRead j V a) =
        a.comp (evalLinear V T e₀) := by
    apply LinearMap.ext
    intro x
    change nativeActualLocalFreeColumn p V (nativeActualLocalFreeColumnRead j V a) x = a (evalLinear V T e₀ x)
    simpa only [mark] using nativeActualLocalFreeColumn_reads_mark j p V a x
  have hread := nativeActualLocalFreeColumnRead_face j U W h r f
  have hins := nativeActualLocalFreeColumn_face p U W h r
    (P.ringLoc rightE0V2_nonempty rightE0V2_subset) (P.modLoc rightE0V2_nonempty rightE0V2_subset)
    (nativeActualLocalFreeColumnRead j U f)
  calc
    _ = r.map (nativeActualLocalFreeColumn p U (nativeActualLocalFreeColumnRead j U f)) :=
      congrArg (fun a : NativeActualEndOnOpen T U => r.map a) (hmark U f).symm
    _ = nativeActualLocalFreeColumn p W
          (nativeActualSectionsRestriction U W h T (nativeActualLocalFreeColumnRead j U f)) := hins
    _ = nativeActualLocalFreeColumn p W (nativeActualLocalFreeColumnRead j W (r.map f)) :=
      congrArg (fun x : chartSections W T => nativeActualLocalFreeColumn p W x) hread.symm
    _ = _ := hmark W (r.map f)

#print axioms nativeD5PublishedCompletedV2USixth_rightE0_face
end HigherReconstruction.D5ActualAffine
end
