import D5ActualBundleTransportRecoverMap
import D5ActualRelativeSectionUnit

/-! For the fixed scheme isomorphism, the composite structure
scalar is just restriction to the literal double inverse open.
The same double-inverse identity yields the semilinear unit of
the originally selected U into its actual transported bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualIso_doublePreimage_scalar (ε : X ≅ Y) (W : Y.Opens) (r : chartRing W) :
    (ε.inv.app (ε.hom ⁻¹ᵁ W)).hom ((ε.hom.app W).hom r) =
      (Y.presheaf.map (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op).hom r := by
  have h := Scheme.congr_app ε.inv_hom_id W
  rw [Scheme.id_app, Category.id_comp] at h
  change ε.hom.app W ≫ ε.inv.app (ε.hom ⁻¹ᵁ W) =
    Y.presheaf.map (eqToHom (nativeActualIso_doublePreimage ε W)).op at h
  have arrow : (eqToHom (nativeActualIso_doublePreimage ε W)).op =
      (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op := Subsingleton.elim _ _
  rw [arrow] at h
  exact DFunLike.congr_fun (congrArg (fun k => k.hom) h) r

def nativeActualBundleTransportIsoUnit (ε : X ≅ Y) (U : Y.Modules) :
    NativeActualRelativeSectionUnit ε.hom U ((nativeActualBundleTransportAlongIso ε).obj U) := by
  let G := (TopologicalSpace.Opens.map ε.hom.base).op ⋙ (TopologicalSpace.Opens.map ε.inv.base).op
  let E (W : Y.Opensᵒᵖ) : W ⟶ G.obj W :=
    (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W.unop))).op
  let η : U.val.presheaf ⟶ nativeActualSectionsOnPreimages ε.hom
      ((nativeActualBundleTransportAlongIso ε).obj U) := by
    refine { app := fun W => U.val.presheaf.map (E W), naturality := ?_ }
    intro V W a
    change U.val.presheaf.map a ≫ U.val.presheaf.map (E W) =
      U.val.presheaf.map (E V) ≫ U.val.presheaf.map (G.map a)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun z : V ⟶ G.obj W => U.val.presheaf.map z) (Subsingleton.elim _ _)
  refine ⟨η, ?_⟩
  intro W r x
  let V := ε.inv ⁻¹ᵁ (ε.hom ⁻¹ᵁ W)
  let a : op W ⟶ op V := (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op
  let y : chartSections V U := U.val.presheaf.map a x
  let b : chartRing V := (ε.inv.app (ε.hom ⁻¹ᵁ W)).hom ((ε.hom.app W).hom r)
  change U.val.presheaf.map a (r • x) = b • y
  have read : b = (Y.presheaf.map a).hom r := nativeActualIso_doublePreimage_scalar ε W r
  rw [read]
  exact U.val.map_smul a r x

theorem nativeActualBundleTransportIsoUnit_reads (ε : X ≅ Y) (U : Y.Modules)
    (W : Y.Opens) (x : chartSections W U) :
    (nativeActualBundleTransportIsoUnit ε U).nat.app (op W) x =
      nativeActualSectionsRestriction W (ε.inv ⁻¹ᵁ (ε.hom ⁻¹ᵁ W))
        (le_of_eq (nativeActualIso_doublePreimage ε W)) U x := rfl

#print axioms nativeActualIso_doublePreimage_scalar
#print axioms nativeActualBundleTransportIsoUnit
#print axioms nativeActualBundleTransportIsoUnit_reads
end HigherReconstruction.D5ActualAffine
end
