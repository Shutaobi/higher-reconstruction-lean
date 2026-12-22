import HigherReconstruction.HR67SameFFiniteCechLocalInsertionInverse
import HigherReconstruction.D5GeoCechSquare

/-! Square-zero on X itself, before any direct image. The cochains and
differentials are the exact existing original sheaf products and signed
face maps. Apply the existing signed square theorem to their native
evaluated restriction maps on every W, then take sheaf extensionality.
This supplies the upstairs kernel factor for local positive exactness. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X]

section Evaluation
variable (W : X.Opens)

local instance localSourceSquareRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance localSourceSquareSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

private def nativeSameFFiniteCechSourceStrictRestrictions :
    StrictRestrictions (B := chartRing W) (E := NativeSameFFiniteCechSheafSlotSections X W) where
  restrict := fun {_ _} a => nativeSameFFiniteCechLocalRestrict X W a
  trans := by
    intro s t z a b x
    exact nativeSameFFiniteCechLocalRestrict_comp_apply X W a b x

private theorem nativeSameFFiniteCechSourceDifferential_evalSquare (n : ℕ)
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n))
    (q : Intersection (nativeSameFFiniteAffineSize X) ((n + 1) + 1)) :
    nativeSameFFiniteCechSheafSectionCoordinates X W ((n + 1) + 1)
      (((nativeSameFFiniteStructureCechSheafDifferential X (n + 1)).val.app (op W)).hom
        (((nativeSameFFiniteStructureCechSheafDifferential X n).val.app (op W)).hom x)) q = 0 := by
  let D (j : ℕ) := ((nativeSameFFiniteStructureCechSheafDifferential X j).val.app (op W)).hom
  let C (j : ℕ) := nativeSameFFiniteCechSheafSectionCoordinates X W j
  let A := nativeSameFFiniteCechSheafSectionRestrictions X W
  let S := nativeSameFFiniteCechSourceStrictRestrictions X W
  have h : C (n + 1) (D n x) = delta (B := chartRing W) A n (C n x) :=
    funext (nativeSameFFiniteCechSheafSectionCoordinates_delta X W n x)
  have hz : delta (B := chartRing W) S.edges (n + 1)
      (delta (B := chartRing W) S.edges n (C n x)) = 0 :=
    DFunLike.congr_fun (S.delta_square n) (C n x)
  change C ((n + 1) + 1) (D (n + 1) (D n x)) q = 0
  calc
    _ = delta (B := chartRing W) A (n + 1) (C (n + 1) (D n x)) q :=
      nativeSameFFiniteCechSheafSectionCoordinates_delta X W (n + 1) (D n x) q
    _ = _ := by
      rw [h]
      exact congrFun hz q

end Evaluation

theorem nativeSameFFiniteStructureCechSourceDifferential_square (n : ℕ) :
    nativeSameFFiniteStructureCechSheafDifferential X n ≫
      nativeSameFFiniteStructureCechSheafDifferential X (n + 1) = 0 := by
  apply Pi.hom_ext
  intro q
  change (nativeSameFFiniteStructureCechSheafDifferential X n ≫
      nativeSameFFiniteStructureCechSheafDifferential X (n + 1)) ≫
        nativeSameFFiniteStructureCechSheafProj X ((n + 1) + 1) q =
    (0 : nativeSameFFiniteStructureCechSheafCochains X n ⟶
        nativeSameFFiniteStructureCechSheafCochains X ((n + 1) + 1)) ≫
      nativeSameFFiniteStructureCechSheafProj X ((n + 1) + 1) q
  rw [Limits.zero_comp]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact nativeSameFFiniteCechSourceDifferential_evalSquare X W.unop n x q

#print axioms nativeSameFFiniteStructureCechSourceDifferential_square
end HigherReconstruction.D5ActualAffine
end
