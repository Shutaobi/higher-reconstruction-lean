import HigherReconstruction.HR67SameFFiniteCechBaseCutCochainIso
import HigherReconstruction.HR67SameFFiniteCechBaseCutCoordinateNaturality

/-! Restricting from W to W' is an ordinary cochain map on the same
cut covers. This follows from the native presheaf nature of the
original pushed differential and the checked comparison, not from
any comparison with higher direct images. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechBasePushedDelta_restrict (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (n : ℕ)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n))) :
    nativeSameFFiniteCechBasePushedDelta f W' n
        (nativeSameFFiniteCechBasePushedRestriction f b n x) =
      nativeSameFFiniteCechBasePushedRestriction f b (n + 1)
        (nativeSameFFiniteCechBasePushedDelta f W n x) :=
  PresheafOfModules.naturality_apply
    (((nativeSameFActualModuleDirectImageFunctor f).map
      (nativeSameFFiniteStructureCechSheafDifferential X n)).val) (homOfLE b).op x

theorem nativeSameFFiniteCechBaseCutDelta_restrict (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (n : ℕ)
    (z : Slots (NativeSameFFiniteCechBaseCutSections f W) n) :
    nativeSameFFiniteCechBaseCutDelta f W' n
        (nativeSameFFiniteCechBaseCutTuplesRestriction f b n z) =
      nativeSameFFiniteCechBaseCutTuplesRestriction f b (n + 1)
        (nativeSameFFiniteCechBaseCutDelta f W n z) := by
  obtain ⟨x, rfl⟩ := (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n).surjective z
  let x' := nativeSameFFiniteCechBasePushedRestriction f b n x
  let dx := nativeSameFFiniteCechBasePushedDelta f W n x
  let dx' := nativeSameFFiniteCechBasePushedRestriction f b (n + 1) dx
  calc
    _ = nativeSameFFiniteCechBaseCutDelta f W' n
          (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' n x') :=
      congrArg (fun v => nativeSameFFiniteCechBaseCutDelta f W' n v)
        (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_restrict f b n x).symm
    _ = nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' (n + 1)
          (nativeSameFFiniteCechBasePushedDelta f W' n x') :=
      (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta f W' n x').symm
    _ = nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' (n + 1) dx' :=
      congrArg (fun v => nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' (n + 1) v)
        (nativeSameFFiniteCechBasePushedDelta_restrict f b n x)
    _ = nativeSameFFiniteCechBaseCutTuplesRestriction f b (n + 1)
          (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W (n + 1) dx) :=
      nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_restrict f b (n + 1) dx
    _ = _ := congrArg (fun v => nativeSameFFiniteCechBaseCutTuplesRestriction f b (n + 1) v)
      (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_delta f W n x)

#print axioms nativeSameFFiniteCechBasePushedDelta_restrict
#print axioms nativeSameFFiniteCechBaseCutDelta_restrict
end HigherReconstruction.D5ActualAffine
end
