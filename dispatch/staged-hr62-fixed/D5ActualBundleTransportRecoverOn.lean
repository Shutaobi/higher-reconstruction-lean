import D5ActualTransportIsoFrameRestrictions

/-! Invert the scalar restriction on one actual inverse open. A
map on the transported sheaf is linear for the original structure
ring there because that ring is reached by the true app isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} (ε : X ≅ Y) {M N : Y.Modules}
variable (f : (nativeActualBundleTransportAlongIso ε).obj M ⟶ (nativeActualBundleTransportAlongIso ε).obj N)

def nativeActualTransportRecoverOn (W : X.Opens) :
    chartSections (ε.inv ⁻¹ᵁ W) M →ₗ[chartRing (ε.inv ⁻¹ᵁ W)] chartSections (ε.inv ⁻¹ᵁ W) N := by
  let E := nativeActualIsoAppRingEquiv ε W
  let F : chartSections W ((nativeActualBundleTransportAlongIso ε).obj M) →ₗ[chartRing W]
      chartSections W ((nativeActualBundleTransportAlongIso ε).obj N) := (f.val.app (op W)).hom
  refine { toFun := fun x => F x, map_add' := fun x y => F.map_add x y, map_smul' := ?_ }
  intro a x
  have h := F.map_smul (E.symm a)
    (show chartSections W ((nativeActualBundleTransportAlongIso ε).obj M) from x)
  change F (E (E.symm a) • x) = E (E.symm a) •
    (show chartSections (ε.inv ⁻¹ᵁ W) N from F x) at h
  simpa only [E.apply_symm_apply] using h

theorem nativeActualTransportRecoverOn_reads (W : X.Opens) (x : chartSections (ε.inv ⁻¹ᵁ W) M) :
    nativeActualTransportRecoverOn ε f W x = f.val.app (op W) x := rfl

theorem nativeActualTransportRecoverOn_natural {V W : X.Opens} (h : W ≤ V)
    (h' : ε.inv ⁻¹ᵁ W ≤ ε.inv ⁻¹ᵁ V) (x : chartSections (ε.inv ⁻¹ᵁ V) M) :
    nativeActualTransportRecoverOn ε f W
      (nativeActualSectionsRestriction (ε.inv ⁻¹ᵁ V) (ε.inv ⁻¹ᵁ W) h' M x) =
    nativeActualSectionsRestriction (ε.inv ⁻¹ᵁ V) (ε.inv ⁻¹ᵁ W) h' N
      (nativeActualTransportRecoverOn ε f V x) := by
  have e := PresheafOfModules.naturality_apply f.val (homOfLE h).op x
  change nativeActualTransportRecoverOn ε f W
      (nativeActualSectionsRestriction V W h ((nativeActualBundleTransportAlongIso ε).obj M) x) =
    nativeActualSectionsRestriction V W h ((nativeActualBundleTransportAlongIso ε).obj N)
      (nativeActualTransportRecoverOn ε f V x) at e
  rw [nativeActualBundleTransportSections_restrict ε M h h',
    nativeActualBundleTransportSections_restrict ε N h h'] at e
  exact e

#print axioms nativeActualTransportRecoverOn_reads
#print axioms nativeActualTransportRecoverOn_natural
end HigherReconstruction.D5ActualAffine
end
