import D5ActualBundleTransportEndEquiv
import D5ActualContractionGammaHomNaturality
import D5ActualTransportIsoFrameRestrictions

/-! The actual End equivalence for the chosen old U also preserves
the actual contraction scalars, whenever the exact old scheme
identification respects that contraction. This does not substitute
a newly defined scalar dictionary for the original one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualTransportEndEquiv_globalScalar
    (ε : X ≅ Y) (U : Y.Modules) (a : X.presheaf.obj (op (⊤ : X.Opens))) :
    nativeActualTransportEndEquiv ε U (nativeActualGlobalEnd_scalarRingHom U (ε.inv.appTop.hom a)) =
      nativeActualGlobalEnd_scalarRingHom ((nativeActualBundleTransportAlongIso ε).obj U) a := by
  apply nativeActualGlobalEnd_ext
  intro W x
  let V := ε.inv ⁻¹ᵁ W
  let z : chartSections V U := x
  let r : chartRing W := nativeActualOpenRingRestriction ⊤ W le_top a
  let q : chartRing V := nativeActualOpenRingRestriction ⊤ V le_top (ε.inv.appTop.hom a)
  have agree : (ε.inv.app W).hom r = q :=
    nativeActualIsoAppRingEquiv_restrict ε (V := (⊤ : X.Opens)) (W := W) le_top le_top a
  rw [nativeActualTransportEndEquiv_reads]
  calc
    _ = evalLinear V U (nativeActualGlobalEnd_scalar U (ε.inv.appTop.hom a)) z :=
      nativeActualTransportMap_reads_section ε _ W z
    _ = q • z := nativeActualGlobalEnd_scalar_reads U (ε.inv.appTop.hom a) V z
    _ = (ε.inv.app W).hom r • z := congrArg (fun v : chartRing V => v • z) agree.symm
    _ = _ := rfl

theorem nativeActualTransportEndEquiv_contractionScalar {R : CommRingCat.{u}}
    (ε : X ≅ Y) (U : Y.Modules) (π : X ⟶ Spec R) (π' : Y ⟶ Spec R)
    (square : ε.inv ≫ π = π') (r : R) :
    nativeActualTransportEndEquiv ε U
      (nativeActualGlobalEnd_scalarRingHom U (nativeActualContractionGammaHom π' r)) =
    nativeActualGlobalEnd_scalarRingHom ((nativeActualBundleTransportAlongIso ε).obj U)
      (nativeActualContractionGammaHom π r) := by
  have sq : ε.inv ≫ π = π' ≫ Spec.map (𝟙 R) := by
    simpa only [Spec.map_id, Category.comp_id] using square
  have natural : ε.inv.appTop.hom (nativeActualContractionGammaHom π r) =
      nativeActualContractionGammaHom π' r :=
    nativeActualContractionGammaHom_natural π π' ε.inv (𝟙 R) sq r
  simpa only [natural] using nativeActualTransportEndEquiv_globalScalar ε U (nativeActualContractionGammaHom π r)

def nativeActualTransportEndAlgEquivAlongContraction {R : CommRingCat.{u}}
    (ε : X ≅ Y) (U : Y.Modules) (π : X ⟶ Spec R) (π' : Y ⟶ Spec R)
    (square : ε.inv ≫ π = π') :
    letI : Algebra R (End U) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') U
    letI : Algebra R (End ((nativeActualBundleTransportAlongIso ε).obj U)) :=
      nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π) ((nativeActualBundleTransportAlongIso ε).obj U)
    End U ≃ₐ[R] End ((nativeActualBundleTransportAlongIso ε).obj U) := by
  letI : Algebra R (End U) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') U
  letI : Algebra R (End ((nativeActualBundleTransportAlongIso ε).obj U)) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π) ((nativeActualBundleTransportAlongIso ε).obj U)
  exact { nativeActualTransportEndEquiv ε U with
    commutes' := nativeActualTransportEndEquiv_contractionScalar ε U π π' square }

#print axioms nativeActualTransportEndEquiv_globalScalar
#print axioms nativeActualTransportEndEquiv_contractionScalar
#print axioms nativeActualTransportEndAlgEquivAlongContraction
end HigherReconstruction.D5ActualAffine
end
