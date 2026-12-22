import HigherReconstruction.HR67SameFGenericSectionRead
import HigherReconstruction.JEBirational

/-! Degree zero of the same contraction: finite actual Gamma and its
actual injective generic restriction suffice over the normal target.
The identification is the original scalar map, not a choice of an
abstract ring equivalence. This does not use higher vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R]
variable (f : X ⟶ Spec R) (η : Spec (NativeSameFFractionRing R) ⟶ X)
variable (hη : η ≫ f = Spec.map (nativeSameFFractionMap R))
variable (normal : Normal R)
variable (finite : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
    nativeSameFGlobalStructureAlgebra f
  Module.Finite R (NativeSameFGlobalSectionRing X))
variable (generic : Function.Injective η.appTop.hom)

include hη normal finite generic in
theorem nativeSameFGlobalStructureScalar_bijective :
    Function.Bijective (nativeActualContractionGammaHom f) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : Module.Finite R (NativeSameFGlobalSectionRing X) := finite
  have hgen : Function.Injective (nativeSameFGenericSectionRead f η hη) :=
    (nativeSameFGenericSectionRead_injective_iff f η hη).2 generic
  have hscalar : algebraMap R (NativeSameFGlobalSectionRing X) = nativeActualContractionGammaHom f :=
    RingHom.ext (nativeSameFGlobalStructureScalar_read f)
  have bij := HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime.Sections.global
    normal (nativeSameFGenericSectionRead f η hη) hgen
  rw [hscalar] at bij
  exact bij

include hη normal finite generic in
def nativeSameFGlobalStructureEquiv :
    R ≃+* NativeSameFGlobalSectionRing X :=
  RingEquiv.ofBijective (nativeActualContractionGammaHom f)
    (nativeSameFGlobalStructureScalar_bijective f η hη normal finite generic)

theorem nativeSameFGlobalStructureEquiv_read (r : R) :
    nativeSameFGlobalStructureEquiv f η hη normal finite generic r =
      nativeActualContractionGammaHom f r := rfl

#print axioms nativeSameFGlobalStructureScalar_bijective
#print axioms nativeSameFGlobalStructureEquiv_read
end HigherReconstruction.D5ActualAffine
end
