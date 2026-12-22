import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31

/-! Exact iso invariance of the *native* K perfect divisor, retaining
the original R-cone witness itself and composing its Arrow iso. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem nativeKoszulPerfectFamily_arrowIso_iff31
    {A B C D : derived31 F} {f : A ⟶ B} {g : C ⟶ D}
    (e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk g) :
    nativeKoszulPerfectConeFamily31 s f ↔ nativeKoszulPerfectConeFamily31 s g := by
  constructor
  · rintro ⟨X,Y,t,ht,⟨i⟩⟩
    exact ⟨X,Y,t,ht,⟨i ≪≫ e⟩⟩
  · rintro ⟨X,Y,t,ht,⟨i⟩⟩
    exact ⟨X,Y,t,ht,⟨i ≪≫ e.symm⟩⟩

#print axioms nativeKoszulPerfectFamily_arrowIso_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
