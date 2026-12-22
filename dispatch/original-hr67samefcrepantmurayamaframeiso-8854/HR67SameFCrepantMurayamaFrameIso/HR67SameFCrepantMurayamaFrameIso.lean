import HigherReconstruction.HR67SameFCanonicalUnitMarkedRestrictionIso

/-! Compare the original structure sheaf with the line used by
Murayama A(i)(a), after supplying the actual crepancy comparison.
For the frozen §7.8 application, B is Spec R, the base line omegaB
is H^(-3)(D_B), P is the ordinary pullback f^*omegaB with its
canonical unit, and omegaX is H^(-3)(f^!D_B). The isomorphism nu is
the crepancy comparison on these two sheaves. The chosen base
trivialization comes from the same complete local Gorenstein
hypersurface. This file transports and reads those inputs; it
does not construct dualizing complexes or use any vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
  {omegaB : (Spec R).Modules} {P omegaX : X.Modules}
  (eB : nativeStructureModule (Spec R) ≅ omegaB)
  (eta : NativeActualRelativeSectionUnit f omegaB P)
  (hEta : eta.IsCanonicalPullbackUnit) (nu : P ≅ omegaX)

def nativeSameFCrepantMurayamaFrameIso : nativeStructureModule X ≅ omegaX :=
  (nativeSameFCanonicalUnitMarkedRestrictionIso f eB eta hEta).trans nu

theorem nativeSameFCrepantMurayamaFrameIso_hom_reads :
    (nativeActualRelativeStructureUnit f).postcompose
      (nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu).hom =
      (eta.postcompose nu.hom).precomposeOriginalModule eB.hom := by
  change (nativeActualRelativeStructureUnit f).postcompose
    ((nativeSameFCanonicalUnitMarkedRestrictionIso f eB eta hEta).hom ≫ nu.hom) = _
  rw [postcompose_comp, nativeSameFCanonicalUnitMarkedRestrictionIso_hom_reads]
  apply eq_of_nat
  ext W x
  rfl

theorem nativeSameFCrepantMurayamaFrameIso_unit (W : (Spec R).Opens) :
    (nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu).hom.val.app (op (f ⁻¹ᵁ W))
        (1 : chartRing (f ⁻¹ᵁ W)) =
      nu.hom.val.app (op (f ⁻¹ᵁ W))
        (eta.nat.app (op W) (eB.hom.val.app (op W) (1 : chartRing W))) := by
  have h := congrArg
    (fun a : NativeActualRelativeSectionUnit f (nativeStructureModule (Spec R)) omegaX =>
      a.nat.app (op W) (1 : chartRing W))
    (nativeSameFCrepantMurayamaFrameIso_hom_reads f eB eta hEta nu)
  change (nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu).hom.val.app (op (f ⁻¹ᵁ W))
      ((f.app W).hom (1 : chartRing W)) =
    nu.hom.val.app (op (f ⁻¹ᵁ W))
      (eta.nat.app (op W) (eB.hom.val.app (op W) (1 : chartRing W))) at h
  rw [map_one (f.app W).hom] at h
  exact h

#print axioms nativeSameFCrepantMurayamaFrameIso_hom_reads
#print axioms nativeSameFCrepantMurayamaFrameIso_unit
end HigherReconstruction.D5ActualAffine
end
