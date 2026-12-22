import HigherReconstruction.DiagonalBRTVNativeAllKoszulHZeroToHomotopyFunctor31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyCongruence31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulClassEqFromHomotopy31

/-! Faithfulness on a fixed original Hom carrier. Reflection uses
the actual congruence quotient, not equality after derived localization.
The already checked forward class map is not replaced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeAllKoszulHZeroToHomotopyClass_injective31 {A B : KoszulBounded31 F} :
    Function.Injective (nativeAllKoszulHZeroToHomotopyClass31 (A:=A) (B:=B)) := by
  intro x y h
  obtain ⟨f,rfl⟩ := nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B) x
  obtain ⟨g,rfl⟩ := nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B) y
  have e : (nativeKoszulHomotopyProjection31 F).map f =
      (nativeKoszulHomotopyProjection31 F).map g :=
    (nativeAllKoszulHZeroToHomotopyClass_read31 f).symm.trans
      (h.trans (nativeAllKoszulHZeroToHomotopyClass_read31 g))
  exact nativeAllKoszulStrictClass_eq_of_homotopy31 f g
    ((nativeKoszulHomotopy_eq_iff31 f g).mp e)

#print axioms nativeAllKoszulHZeroToHomotopyClass_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
