import D5ActualOpenSpecSectionIso

/-! On every actual open a scheme isomorphism induces exactly the
given structure-sheaf section isomorphism in the correct direction.
It is the inverse arrow of the specified scheme identification. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

def nativeActualIsoAppRingEquiv (ε : X ≅ Y) (W : X.Opens) :
    chartRing W ≃+* chartRing (ε.inv ⁻¹ᵁ W) := by
  have h : W ≤ ε.inv.opensRange := by
    rw [Scheme.Hom.opensRange_of_isIso ε.inv]
    exact le_top
  letI := ε.inv.isIso_app W h
  exact (asIso (ε.inv.app W)).commRingCatIsoToRingEquiv

theorem nativeActualIsoAppRingEquiv_reads (ε : X ≅ Y) (W : X.Opens) (a : chartRing W) :
    nativeActualIsoAppRingEquiv ε W a = (ε.inv.app W).hom a :=
  rfl

#print axioms nativeActualIsoAppRingEquiv
#print axioms nativeActualIsoAppRingEquiv_reads
end HigherReconstruction.D5ActualAffine
end
