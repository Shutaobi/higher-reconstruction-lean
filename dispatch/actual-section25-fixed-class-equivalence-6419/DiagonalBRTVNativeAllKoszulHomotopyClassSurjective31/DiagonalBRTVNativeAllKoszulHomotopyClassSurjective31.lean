import HigherReconstruction.DiagonalBRTVNativeAllKoszulHZeroToHomotopyFunctor31

/-! The fixed Hom value of the same forward class map is onto the
native homotopy quotient. Use one strict representative supplied by
the actual quotient and the already checked read of that exact map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeAllKoszulHZeroToHomotopyClass_surjective31 {A B : KoszulBounded31 F} :
    Function.Surjective (nativeAllKoszulHZeroToHomotopyClass31 (A:=A) (B:=B)) := by
  intro y
  have h : Function.Surjective
      ((nativeKoszulHomotopyProjection31 F).map (X:=A) (Y:=B)) :=
    (nativeKoszulHomotopyProjection31 F).map_surjective
  obtain ⟨f,hf⟩ := h y
  exact ⟨Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f),
    (nativeAllKoszulHZeroToHomotopyClass_read31 f).trans hf⟩

#print axioms nativeAllKoszulHZeroToHomotopyClass_surjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
