import HigherReconstruction.HR67SameFFiniteCechBaseCutCoordinateAddEquiv
import HigherReconstruction.HR67SameFFiniteCechBaseCutDeltaSquare

/-! The actual pushed sheaf product evaluated on W, and the cut-cover
section tuple at this same W, are isomorphic as ordinary additive
cochains. This records literal maps, both directions, and the square
on the original pushforward. It is not a derived-functor comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechBasePushedDelta (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n)) →+
    chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X (n + 1))) :=
  (((nativeSameFActualModuleDirectImageFunctor f).map
    (nativeSameFFiniteStructureCechSheafDifferential X n)).val.app (op W)).hom.toAddMonoidHom

theorem nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n))) :
    nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W (n + 1)
        (nativeSameFFiniteCechBasePushedDelta f W n x) =
      nativeSameFFiniteCechBaseCutDelta f W n
        (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n x) := by
  simp only [nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_apply]
  refine (nativeSameFFiniteCechBaseCutCoordinates_delta f W n x).trans ?_
  funext q
  rfl

theorem nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_symm_delta (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) (x : Slots (NativeSameFFiniteCechBaseCutSections f W) n) :
    (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W (n + 1)).symm
        (nativeSameFFiniteCechBaseCutDelta f W n x) =
      nativeSameFFiniteCechBasePushedDelta f W n
        ((nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n).symm x) := by
  apply (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W (n + 1)).injective
  rw [AddEquiv.apply_symm_apply, nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta,
    AddEquiv.apply_symm_apply]

section
local instance nativeSameFCechCutCochainSlotModule (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (NativeSameFFiniteCechBaseCutSections f W ∅)
      (NativeSameFFiniteCechBaseCutSections f W s) :=
  Module.compHom _
    (nativeSameFFiniteCechBaseCutFaceSectionMap f W (Finset.empty_subset s)).hom

theorem nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_cochain (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W (n + 1)).toAddMonoidHom.comp
        (nativeSameFFiniteCechBasePushedDelta f W n) =
      (nativeSameFFiniteCechBaseCutDelta f W n).toAddMonoidHom.comp
        (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  exact nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta f W n x

end

theorem nativeSameFFiniteCechBasePushedDelta_square (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    (nativeSameFFiniteCechBasePushedDelta f W (n + 1)).comp
        (nativeSameFFiniteCechBasePushedDelta f W n) = 0 := by
  apply AddMonoidHom.ext
  intro x
  change nativeSameFFiniteCechBasePushedDelta f W (n + 1)
      (nativeSameFFiniteCechBasePushedDelta f W n x) = 0
  apply (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W ((n + 1) + 1)).injective
  rw [map_zero, nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta,
    nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta, nativeSameFFiniteCechBaseCutDelta_square]

#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta
#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_symm_delta
#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_cochain
#print axioms nativeSameFFiniteCechBasePushedDelta_square
end HigherReconstruction.D5ActualAffine
end
