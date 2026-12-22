import D5ActualOriginalOldSameUOrderedTopFaceAddEquiv
import D5ActualOriginalOldSameUWindowRestriction

/-! The exact old-U identifications commute with each original ordered
inclusion and therefore preserve each distinct signed face term.
Only the specified old literal cover is involved. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOrderedTopFaceAddEquiv_restrict
    (U : (independentOldRawScheme K).Modules) {s t : Finset (Fin 6)} (h : s ⊆ t)
    (x : chartSections (nativeD5OriginalCechWindow K ⊤ s)
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) :
    nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U t
      (nativeActualSectionsRestriction (nativeD5OriginalCechWindow K ⊤ s)
        (nativeD5OriginalCechWindow K ⊤ t)
        (leOfHom (nativeD5OriginalCechWindow_restriction K ⊤ h))
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) x) =
      nativeActualSectionsRestriction
        (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s)
        (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) t)
        (nativeAtlasFiniteIntersection_subset (nativeD5OriginalOldSameUOrderedSixCover K) h) U
        (nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s x) := by
  let T₀ := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
  let A := nativeD5OriginalCechWindow K ⊤ s
  let B := nativeD5OriginalCechWindow K ⊤ t
  let A' := nativeD5OriginalOldSameUOldWindow K A
  let B' := nativeD5OriginalOldSameUOldWindow K B
  let S := nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s
  let Z := nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) t
  let F := U.val.presheaf
  let k : B ≤ A := leOfHom (nativeD5OriginalCechWindow_restriction K ⊤ h)
  let a : op A' ⟶ op B' := (homOfLE (nativeD5OriginalOldSameUOldWindow_mono K k)).op
  let jₛ : op A' ⟶ op S := (nativeD5OriginalOldSameUOrderedTopFaceIso K s).hom
  let jₜ : op B' ⟶ op Z := (nativeD5OriginalOldSameUOrderedTopFaceIso K t).hom
  let l : op S ⟶ op Z :=
    (homOfLE (nativeAtlasFiniteIntersection_subset (nativeD5OriginalOldSameUOrderedSixCover K) h)).op
  let z : chartSections A' U := x
  have read : (nativeActualSectionsRestriction A B k T₀ x : chartSections B' U) = F.map a z :=
    nativeD5OriginalOldSameUSections_restrict K U k x
  change F.map jₜ (nativeActualSectionsRestriction A B k T₀ x) =
    F.map l (F.map jₛ z)
  have paths : a ≫ jₜ = jₛ ≫ l := Subsingleton.elim _ _
  let ev (f : F.obj (op A') ⟶ F.obj (op Z)) := f z
  calc
    _ = F.map jₜ (F.map a z) := congrArg (fun v : chartSections B' U => F.map jₜ v) read
    _ = F.map (a ≫ jₜ) z := (congrArg ev (F.map_comp a jₜ)).symm
    _ = F.map (jₛ ≫ l) z := congrArg (fun f : op A' ⟶ op Z => F.map f z) paths
    _ = _ := congrArg ev (F.map_comp jₛ l)

#print axioms nativeD5OriginalOldSameUOrderedTopFaceAddEquiv_restrict
end HigherReconstruction.D5ActualAffine
end
