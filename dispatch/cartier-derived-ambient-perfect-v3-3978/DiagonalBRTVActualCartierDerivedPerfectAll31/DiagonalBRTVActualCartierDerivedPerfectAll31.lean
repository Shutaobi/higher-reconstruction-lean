import HigherReconstruction.DiagonalBRTVActualCartierAmbientPerfect31
import HigherReconstruction.DiagonalBRTVActualCartierAmbientPushforward31

/-! The perfect-pushforward condition holds on every object of the
original first derived category. This is the precise ordinary
all-object condition in BRTV Proposition 2.25 for this fixed
Cartier affine, retaining the actual coefficient functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)

include a in
theorem actualCartierDerivedPushforward_perfect31 (X : FirstDerived R) :
    FirstDerivedPerfect31 ((actualCartierDerivedPushforward31 s).obj X) := by
  let A := (Localization.Construction.objEquiv (quasiIso R)).symm X
  have hA : (qAc R).obj A = X :=
    (Localization.Construction.objEquiv (quasiIso R)).apply_symm_apply X
  rw [← hA]
  change nativePerfectK31 (P k I) (restrictNativeBounded31 s A)
  exact actualCartierAmbientPerfect31 s a A

#print axioms actualCartierDerivedPushforward_perfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
