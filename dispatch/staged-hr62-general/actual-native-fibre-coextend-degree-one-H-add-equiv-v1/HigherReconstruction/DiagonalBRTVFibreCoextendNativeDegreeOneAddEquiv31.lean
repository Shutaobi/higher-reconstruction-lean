import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneOnClasses31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneBoundaryTransport31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneOnto31

/-! For the supplied exact augmentation and original injective zeroth
ambient term, the actual native degree-one quotient reads additively as
the same R. There is no Ext or dimension identification in this file. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneReadOnClasses_bijective31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    Function.Bijective (actualFibreCoextendDegreeOneReadOnClasses31 s J ι hι h₀ h₁) := by
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := (DiagonalClasses.exacts (actualFibreQuotientHomCochain31 s J) (0+1)).mkQ_surjective x
    obtain ⟨w, rfl⟩ := (DiagonalClasses.exacts (actualFibreQuotientHomCochain31 s J) (0+1)).mkQ_surjective y
    have heq := (actualFibreCoextendDegreeOneReadOnClasses_cls31 s J ι hι h₀ h₁ z).symm.trans
      (hxy.trans (actualFibreCoextendDegreeOneReadOnClasses_cls31 s J ι hι h₀ h₁ w))
    have hb := (actualFibreCoextendDegreeOneRead_eq_iff_sub_boundary31 s J ι hι h₀
      (actualFibreCoextendDegreeOneCycleReadLinear_spec31 s J ι hι h₀ h₁ z)
      (actualFibreCoextendDegreeOneCycleReadLinear_spec31 s J ι hι h₀ h₁ w)).mp heq
    exact (actualFibreCoextendDegreeOneNativeCls_eq_iff_boundary31 s J z w).mpr hb
  · intro r
    obtain ⟨z, hz, hr⟩ := actualFibreCoextendDegreeOneRead_onto31 s a J ι h₀ hJ₀ r
    let z' : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1) := ⟨z, hz⟩
    exact ⟨DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z',
      actualFibreCoextendDegreeOneReadOnClasses_read31 s J ι hι h₀ h₁ z' hr⟩

def actualFibreCoextendNativeDegreeOneAddEquiv31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    DiagonalClasses.H (actualFibreQuotientHomCochain31 s J) (0+1) ≃+ R :=
  (LinearEquiv.ofBijective (actualFibreCoextendDegreeOneReadOnClasses31 s J ι hι h₀ h₁)
    (actualFibreCoextendDegreeOneReadOnClasses_bijective31 s a J ι hι h₀ h₁ hJ₀)).toAddEquiv

theorem actualFibreCoextendNativeDegreeOneAddEquiv_read31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) {r : R}
    (h : actualFibreCoextendDegreeOneRead31 s J ι z.val r) :
    actualFibreCoextendNativeDegreeOneAddEquiv31 s a J ι hι h₀ h₁ hJ₀
        (DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z) = r :=
  actualFibreCoextendDegreeOneReadOnClasses_read31 s J ι hι h₀ h₁ z h

#print axioms actualFibreCoextendDegreeOneReadOnClasses_bijective31
#print axioms actualFibreCoextendNativeDegreeOneAddEquiv31
#print axioms actualFibreCoextendNativeDegreeOneAddEquiv_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
