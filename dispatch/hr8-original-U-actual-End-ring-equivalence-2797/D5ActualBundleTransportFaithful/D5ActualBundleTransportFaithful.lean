import D5ActualBundleTransportAlongIso
import D5ActualSchemeIsoInverseOpen

/-! The transport of the chosen original sheaf detects its genuine
endomorphisms. Every open of the original scheme is reached exactly
as an inverse open of the fixed inverse isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualIso_doublePreimage (ε : X ≅ Y) (V : Y.Opens) :
    ε.inv ⁻¹ᵁ (ε.hom ⁻¹ᵁ V) = V := by
  ext y
  change ε.hom.base (ε.inv.base y) ∈ V ↔ y ∈ V
  rw [nativeActualIso_inv_hom_base]

theorem nativeActualTransportMap_reads_section (ε : X ≅ Y) {M N : Y.Modules} (f : M ⟶ N)
    (W : X.Opens) (x : chartSections (ε.inv ⁻¹ᵁ W) M) :
    ((nativeActualBundleTransportAlongIso ε).map f).val.app (op W) x =
      f.val.app (op (ε.inv ⁻¹ᵁ W)) x := rfl

theorem nativeActualTransportMap_injective (ε : X ≅ Y) (M N : Y.Modules) :
    Function.Injective (fun f : M ⟶ N => (nativeActualBundleTransportAlongIso ε).map f) := by
  intro f g same
  apply SheafOfModules.hom_ext
  ext V x
  let P (Q : Y.Opens) := ∀ z : chartSections Q M, f.val.app (op Q) z = g.val.app (op Q) z
  let W := ε.hom ⁻¹ᵁ V.unop
  have read : P (ε.inv ⁻¹ᵁ W) := by
    intro z
    have h := congrArg
      (fun k : (nativeActualBundleTransportAlongIso ε).obj M ⟶ (nativeActualBundleTransportAlongIso ε).obj N =>
        k.val.app (op W) z) same
    exact (nativeActualTransportMap_reads_section ε f W z).symm.trans
      (h.trans (nativeActualTransportMap_reads_section ε g W z))
  have cmp : ε.inv ⁻¹ᵁ W = V.unop := nativeActualIso_doublePreimage ε V.unop
  exact (show P V.unop from cmp ▸ read) x

#print axioms nativeActualIso_doublePreimage
#print axioms nativeActualTransportMap_reads_section
#print axioms nativeActualTransportMap_injective
end HigherReconstruction.D5ActualAffine
end
