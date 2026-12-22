import D5ActualOriginalOldSameUOrderedSixFaceSpec
import D5ActualOriginalCechWindowAnchor

/-! Each literal ordered top slot for the same transported U reads
the corresponding old original finite meet, with no chart relabelling.
The map is the actual section map of that equality of old opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOrderedTopFace_open (s : Finset (Fin 6)) :
    nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s) =
      nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s := by
  simpa only [nativeD5OriginalCechWindow, top_inf_eq] using
    nativeD5OriginalOldSameUOrderedSixFace_read K s

def nativeD5OriginalOldSameUOrderedTopFaceIso (s : Finset (Fin 6)) :
    op (nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s)) ≅
      op (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s) :=
  eqToIso (congrArg op (nativeD5OriginalOldSameUOrderedTopFace_open K s))

def nativeD5OriginalOldSameUOrderedTopFaceAddEquiv
    (U : (independentOldRawScheme K).Modules) (s : Finset (Fin 6)) :
    chartSections (nativeD5OriginalCechWindow K ⊤ s)
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ≃+
      chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s) U := by
  let V := nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s)
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s
  let F := U.val.presheaf
  let e : F.obj (op V) ≅ F.obj (op W) :=
    F.mapIso (nativeD5OriginalOldSameUOrderedTopFaceIso K s)
  change chartSections V U ≃+ chartSections W U
  exact
    { toFun := fun x => e.hom x
      invFun := fun y => e.inv y
      left_inv := fun x => congrArg (fun k : F.obj (op V) ⟶ F.obj (op V) => k x) e.hom_inv_id
      right_inv := fun y => congrArg (fun k : F.obj (op W) ⟶ F.obj (op W) => k y) e.inv_hom_id
      map_add' := fun x y => e.hom.hom.map_add x y }

theorem nativeD5OriginalOldSameUOrderedTopFaceAddEquiv_apply
    (U : (independentOldRawScheme K).Modules) (s : Finset (Fin 6))
    (x : chartSections (nativeD5OriginalCechWindow K ⊤ s)
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) :
    nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s x =
      U.val.presheaf.map (nativeD5OriginalOldSameUOrderedTopFaceIso K s).hom x := rfl

#print axioms nativeD5OriginalOldSameUOrderedTopFace_open
#print axioms nativeD5OriginalOldSameUOrderedTopFaceAddEquiv
#print axioms nativeD5OriginalOldSameUOrderedTopFaceAddEquiv_apply
end HigherReconstruction.D5ActualAffine
end
