import D5ActualPublishedCompletedV2USixthOriginalSurfaceEndFace
import D5ActualLocalFreeColumnFaces

/-! Scalar-weighted right e₀ multiplication commutes along both actual
completed singleton legs into the mixed V₂–U face. The splitting maps
are those of the same given original T, not a new choice on the overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedV2USixth_originalSurface_rightE0
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
    (e₀ : End T) (mark : p ≫ j = e₀) (b : Bool) (z : Surface c)
    (f : NativeActualEndOnOpen T
      (nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b))) :
    let V := nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b)
    let W := nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    letI : Module (Surface c) (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    letI : Module (Surface c) (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    let d := nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b
    d (z • (f.comp (evalLinear V T e₀))) = z • ((d f).comp (evalLinear W T e₀)) := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  let hs := nativeD5PublishedCompletedMixedSingleton_nonempty b
  let h := nativeD5PublishedCompletedMixedSingleton_subset b
  let V := nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b)
  let W := nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair
  let q : W ≤ V := nativeAtlasFiniteIntersection_subset A h
  let r := P.face hs h
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  letI : Module (Surface c) (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
  letI : Module (Surface c) (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
  let d : NativeActualEndOnOpen T V →ₗ[Surface c] NativeActualEndOnOpen T W :=
    nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b
  have hmark (Q : (publishedIndependentCompleted K c i hi).Opens) (g : NativeActualEndOnOpen T Q) :
      nativeActualLocalFreeColumn p Q (nativeActualLocalFreeColumnRead j Q g) =
        g.comp (evalLinear Q T e₀) := by
    apply LinearMap.ext
    intro x
    change nativeActualLocalFreeColumn p Q (nativeActualLocalFreeColumnRead j Q g) x = g (evalLinear Q T e₀ x)
    simpa only [mark] using nativeActualLocalFreeColumn_reads_mark j p Q g x
  have hread := nativeActualLocalFreeColumnRead_face j V W q r f
  have hins := nativeActualLocalFreeColumn_face p V W q r (P.ringLoc hs h) (P.modLoc hs h)
    (nativeActualLocalFreeColumnRead j V f)
  have hface : d (f.comp (evalLinear V T e₀)) = (d f).comp (evalLinear W T e₀) := by
    change r.map (f.comp (evalLinear V T e₀)) = (r.map f).comp (evalLinear W T e₀)
    calc
      _ = r.map (nativeActualLocalFreeColumn p V (nativeActualLocalFreeColumnRead j V f)) :=
        congrArg (fun g : NativeActualEndOnOpen T V => r.map g) (hmark V f).symm
      _ = nativeActualLocalFreeColumn p W
            (nativeActualSectionsRestriction V W q T (nativeActualLocalFreeColumnRead j V f)) := hins
      _ = nativeActualLocalFreeColumn p W (nativeActualLocalFreeColumnRead j W (r.map f)) :=
        congrArg (fun x : chartSections W T => nativeActualLocalFreeColumn p W x) hread.symm
      _ = _ := hmark W (r.map f)
  exact (d.map_smul z (f.comp (evalLinear V T e₀))).trans
    (congrArg (fun g : NativeActualEndOnOpen T W => z • g) hface)

#print axioms nativeD5PublishedCompletedV2USixth_originalSurface_rightE0
end HigherReconstruction.D5ActualAffine
end
