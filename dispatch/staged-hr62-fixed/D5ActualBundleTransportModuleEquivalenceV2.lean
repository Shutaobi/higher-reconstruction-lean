import D5ActualBundleTransportRoundtripNaturality
import Mathlib.CategoryTheory.Equivalence

/-! The actual module transport along one specified scheme iso is
an equivalence with the actual reverse transport. Both directions
keep their original module functor, not merely their End algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

/-- Both sides restrict the old U section along the same thin open arrow. -/
theorem nativeActualBundleTransportRoundtripArrow_interchanges (ε : X ≅ Y) (U : Y.Modules) :
    (nativeActualBundleTransportAlongIso ε).map (nativeActualBundleTransportRoundtripArrow ε U) =
      nativeActualBundleTransportRoundtripArrow ε.symm ((nativeActualBundleTransportAlongIso ε).obj U) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro z
  let W : Y.Opens := ε.inv ⁻¹ᵁ V.unop
  let V' : X.Opens := ε.hom ⁻¹ᵁ W
  let W' : Y.Opens := ε.inv ⁻¹ᵁ V'
  let a : op W ⟶ op W' :=
    (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op
  let b : V ⟶ op V' :=
    (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε.symm V.unop))).op
  let P := (TopologicalSpace.Opens.map ε.inv.base).op
  change U.val.presheaf.map a z = U.val.presheaf.map (P.map b) z
  exact congrArg (fun k : op W ⟶ op W' => U.val.presheaf.map k z) (Subsingleton.elim _ _)

def nativeActualBundleTransportModuleEquivalence (ε : X ≅ Y) : Y.Modules ≌ X.Modules :=
  Equivalence.mk' (nativeActualBundleTransportAlongIso ε) (nativeActualBundleTransportAlongIso ε.symm)
    (nativeActualBundleTransportRoundtripNatIso ε) (nativeActualBundleTransportRoundtripNatIso ε.symm).symm
    (functor_unitIso_comp := fun U => by
      let Q := (nativeActualBundleTransportAlongIso ε).obj U
      let t := nativeActualBundleTransportRoundtripNatIso ε.symm
      change (nativeActualBundleTransportAlongIso ε).map (nativeActualBundleTransportRoundtripArrow ε U) ≫
        t.inv.app Q = 𝟙 Q
      rw [nativeActualBundleTransportRoundtripArrow_interchanges ε U]
      change t.hom.app Q ≫ t.inv.app Q = 𝟙 Q
      exact congrArg (fun k : (𝟭 X.Modules) ⟶ (𝟭 X.Modules) => k.app Q) t.hom_inv_id)

theorem nativeActualBundleTransportModuleEquivalence_functor (ε : X ≅ Y) :
    (nativeActualBundleTransportModuleEquivalence ε).functor = nativeActualBundleTransportAlongIso ε :=
  rfl

theorem nativeActualBundleTransportModuleEquivalence_inverse (ε : X ≅ Y) :
    (nativeActualBundleTransportModuleEquivalence ε).inverse = nativeActualBundleTransportAlongIso ε.symm :=
  rfl

#print axioms nativeActualBundleTransportRoundtripArrow_interchanges
#print axioms nativeActualBundleTransportModuleEquivalence
#print axioms nativeActualBundleTransportModuleEquivalence_functor
#print axioms nativeActualBundleTransportModuleEquivalence_inverse
end HigherReconstruction.D5ActualAffine
end
