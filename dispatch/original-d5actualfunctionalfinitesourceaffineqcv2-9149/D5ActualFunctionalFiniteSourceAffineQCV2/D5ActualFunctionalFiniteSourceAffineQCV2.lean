import D5ActualFunctionalFiniteSourceSectionEquiv
import D5ActualFiniteProductLocalization
import D5ActualSchemeAffineQCFullSubcategory

/-! The actual finite evaluation source has the same descent as
its finite product of section slots. The comparison uses the
literal biproduct projections, and preserves the actual
restriction on each principal affine pair. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {r : ℕ}

theorem nativeActualFunctionalFiniteSource_localizes (W V : X.Opens) (h : V ≤ W)
    (p : Submonoid (chartRing W)) (hT : NativeActualModuleLocalizes W V h T p) :
    NativeActualModuleLocalizes W V h (nativeActualFunctionalFiniteSource T r) p := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  let B := nativeActualFunctionalFiniteSource T r
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections V T) := nativeActualSectionModule W V h T
  letI : Module R (chartSections V B) := nativeActualSectionModule W V h B
  letI : IsScalarTower R D (chartSections V B) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (Fin r → chartSections V T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let t : chartSections W T →ₗ[R] chartSections V T := nativeActualSectionsRestriction W V h T
  let q : chartSections W B →ₗ[R] chartSections V B := nativeActualSectionsRestriction W V h B
  let L : (Fin r → chartSections W T) →ₗ[R] (Fin r → chartSections V T) :=
    LinearMap.pi (fun i => t.comp (LinearMap.proj i))
  letI : IsLocalizedModule p L :=
    actualFiniteRestrictions_isLocalizedModule p (fun _ : Fin r => t) (fun _ => hT)
  let eW : chartSections W B ≃ₗ[R] (Fin r → chartSections W T) :=
    nativeActualFunctionalFiniteSourceSectionEquiv (T := T) (r := r) W
  let eVD : chartSections V B ≃ₗ[D] (Fin r → chartSections V T) :=
    nativeActualFunctionalFiniteSourceSectionEquiv (T := T) (r := r) V
  let eV : chartSections V B ≃ₗ[R] (Fin r → chartSections V T) := eVD.restrictScalars R
  letI : IsLocalizedModule p (L.comp eW.toLinearMap) := IsLocalizedModule.of_linearEquiv_right p L eW
  have eq : eV.symm.toLinearMap.comp (L.comp eW.toLinearMap) = q := by
    apply LinearMap.ext
    intro x
    apply eV.injective
    change eV (eV.symm (L (eW x))) = eV (q x)
    rw [LinearEquiv.apply_symm_apply]
    funext i
    change t (eW x i) = eV (q x) i
    have hw : eW x i = (nativeActualFunctionalFiniteSourceProjection T i).val.app (op W) x :=
      nativeActualFunctionalFiniteSourceSectionEquiv_apply W x i
    have hv : eV (q x) i = (nativeActualFunctionalFiniteSourceProjection T i).val.app (op V) (q x) := by
      change eVD (q x) i = _
      exact nativeActualFunctionalFiniteSourceSectionEquiv_apply V (q x) i
    rw [hw, hv]
    change T.val.map (homOfLE h).op ((nativeActualFunctionalFiniteSourceProjection T i).val.app (op W) x) =
      (nativeActualFunctionalFiniteSourceProjection T i).val.app (op V) (B.val.map (homOfLE h).op x)
    exact (PresheafOfModules.naturality_apply
      (nativeActualFunctionalFiniteSourceProjection T i).val (homOfLE h).op x).symm
  change IsLocalizedModule p q
  rw [← eq]
  exact IsLocalizedModule.of_linearEquiv p (L.comp eW.toLinearMap) eV.symm

theorem nativeActualFunctionalFiniteSource_affineQC (hT : nativeActualAffineQC X T) :
    nativeActualAffineQC X (nativeActualFunctionalFiniteSource T r) := by
  intro A j hj a
  exact nativeActualFunctionalFiniteSource_localizes j.opensRange (nativeActualChartBasicOpen j a)
    (nativeActualChartBasicOpen_le j a) _ (hT j a)

#print axioms nativeActualFunctionalFiniteSource_localizes
#print axioms nativeActualFunctionalFiniteSource_affineQC
end HigherReconstruction.D5ActualAffine
end
