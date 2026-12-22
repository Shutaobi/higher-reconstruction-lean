import D5ActualBundleTransportAlongIso
import D5ActualSchemeIsoAppRingEquiv
import D5ActualAtlasSectionsRestriction

/-! On the exact given scheme isomorphism, both actual structure
scalars and the transported section module restrict according to
the same open maps. These are the same T sections on the inverse
opens, not just isomorphic abstract local modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualIsoAppRingEquiv_restrict (ε : X ≅ Y) {V W : X.Opens} (h : W ≤ V)
    (h' : ε.inv ⁻¹ᵁ W ≤ ε.inv ⁻¹ᵁ V) (a : chartRing V) :
    nativeActualIsoAppRingEquiv ε W ((X.presheaf.map (homOfLE h).op).hom a) =
      (Y.presheaf.map (homOfLE h').op).hom (nativeActualIsoAppRingEquiv ε V a) := by
  let G := (TopologicalSpace.Opens.map ε.inv.base).op
  have exactFace : G.map (homOfLE h).op = (homOfLE h').op := Subsingleton.elim _ _
  have read := DFunLike.congr_fun (congrArg (fun k => k.hom)
    (ε.inv.naturality (homOfLE h).op)) a
  change (ε.inv.app W).hom ((X.presheaf.map (homOfLE h).op).hom a) =
    (Y.presheaf.map (G.map (homOfLE h).op)).hom ((ε.inv.app V).hom a) at read
  rw [exactFace] at read
  exact read

theorem nativeActualBundleTransportSections_restrict (ε : X ≅ Y) (T : Y.Modules)
    {V W : X.Opens} (h : W ≤ V) (h' : ε.inv ⁻¹ᵁ W ≤ ε.inv ⁻¹ᵁ V)
    (x : chartSections (ε.inv ⁻¹ᵁ V) T) :
    nativeActualSectionsRestriction V W h ((nativeActualBundleTransportAlongIso ε).obj T) x =
      nativeActualSectionsRestriction (ε.inv ⁻¹ᵁ V) (ε.inv ⁻¹ᵁ W) h' T x := by
  let G := (TopologicalSpace.Opens.map ε.inv.base).op
  have exactFace : G.map (homOfLE h).op = (homOfLE h').op := Subsingleton.elim _ _
  change T.val.presheaf.map (G.map (homOfLE h).op) x = T.val.presheaf.map (homOfLE h').op x
  exact congrArg (fun k : G.obj (op V) ⟶ G.obj (op W) => T.val.presheaf.map k x) exactFace

#print axioms nativeActualIsoAppRingEquiv_restrict
#print axioms nativeActualBundleTransportSections_restrict
end HigherReconstruction.D5ActualAffine
end
