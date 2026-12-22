import D5ActualBundleTransportIsoUnit
import D5ActualRelativeSectionUnitDirectImageHom

/-! The actual original bundle iso unit is the ordinary arrow into
the two true inverse direct images. Each component is the
existing double-inverse-open isomorphism on those same sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X Y : Scheme.{u}}

def nativeActualBundleTransportRoundtripArrow (ε : X ≅ Y) (U : Y.Modules) :
    U ⟶ ((nativeActualBundleTransportAlongIso ε) ⋙ (nativeActualBundleTransportAlongIso ε.symm)).obj U :=
  (nativeActualBundleTransportIsoUnit ε U).toDirectImageHom

theorem nativeActualBundleTransportRoundtripArrow_bijective (ε : X ≅ Y) (U : Y.Modules) (W : Y.Opens) :
    Function.Bijective (fun x : chartSections W U =>
      (nativeActualBundleTransportRoundtripArrow ε U).val.app (op W) x) := by
  let W' := ε.inv ⁻¹ᵁ (ε.hom ⁻¹ᵁ W)
  let k : op W ⟶ op W' := (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op
  let e : op W ≅ op W' := eqToIso (congrArg op (nativeActualIso_doublePreimage ε W).symm)
  have he : k = e.hom := Subsingleton.elim _ _
  change Function.Bijective (U.val.presheaf.map k)
  rw [he]
  exact ConcreteCategory.bijective_of_isIso (C := AddCommGrpCat) (U.val.presheaf.map e.hom)

#print axioms nativeActualBundleTransportRoundtripArrow
#print axioms nativeActualBundleTransportRoundtripArrow_bijective
end HigherReconstruction.D5ActualAffine
end
