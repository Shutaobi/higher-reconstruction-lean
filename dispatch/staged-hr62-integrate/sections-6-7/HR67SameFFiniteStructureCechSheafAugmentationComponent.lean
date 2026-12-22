import HigherReconstruction.HR67SameFNativeFiniteGammaAffineCover
import D5ActualCechZeroSlotReadback
import D5ActualAtlasSectionsRestriction
import D5ActualRelativeStructureUnitCanonical
import D5ActualRelativeSectionUnitDirectImageHom

/-! The sheaf-valued augmentation into one literal degree-zero slot
of the original finite cover. It is the original structure unit into
the actual open direct image, not a separately assigned coefficient.
Its value on every open of X is the existing section restriction
after the canonical section isomorphism for that open immersion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (s : Intersection (nativeSameFFiniteAffineSize X) 0)

def nativeSameFFiniteStructureCechSheafZeroTerm : X.Modules :=
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  nativeActualModuleDirectImage U.ι (nativeStructureModule (U : Scheme))

def nativeSameFFiniteStructureCechSheafAugmentComponent :
    nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafZeroTerm X s :=
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  (nativeActualRelativeStructureUnit U.ι).toDirectImageHom

theorem nativeSameFFiniteStructureCechSheafAugmentComponent_domain (W : X.Opens) :
    let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
    U.ι.opensRange ⊓ W = U ⊓ W := by
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  change U.ι.opensRange ⊓ W = U ⊓ W
  rw [Scheme.Opens.opensRange_ι]

theorem nativeSameFFiniteStructureCechSheafAugmentComponent_read
    (W : X.Opens) (x : chartRing W) :
    let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
    (IsOpenImmersion.ΓIso U.ι W).hom
        (((nativeSameFFiniteStructureCechSheafAugmentComponent X s).val.app (op W)).hom x) =
      nativeActualSectionsRestriction W (U.ι.opensRange ⊓ W) inf_le_right
        (nativeStructureModule X) x := by
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  let e := IsOpenImmersion.ΓIso U.ι W
  let h : U.ι.opensRange ⊓ W ≤ W := inf_le_right
  change e.hom ((U.ι.app W).hom x) = (X.presheaf.map (homOfLE h).op).hom x
  exact DFunLike.congr_fun
    (congrArg (fun k : Γ(X, W) ⟶ Γ(X, U.ι.opensRange ⊓ W) => k.hom)
      (IsOpenImmersion.ΓIso_hom_map U.ι W)) x

#print axioms nativeSameFFiniteStructureCechSheafAugmentComponent
#print axioms nativeSameFFiniteStructureCechSheafAugmentComponent_domain
#print axioms nativeSameFFiniteStructureCechSheafAugmentComponent_read
end HigherReconstruction.D5ActualAffine
end
