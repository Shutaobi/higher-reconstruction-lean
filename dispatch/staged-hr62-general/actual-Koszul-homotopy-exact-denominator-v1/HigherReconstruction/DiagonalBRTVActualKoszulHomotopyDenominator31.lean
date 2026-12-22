import HigherReconstruction.DiagonalBRTVActualKoszulQuasiReflection31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyDerived31

/-! A raw strict K arrow represents a homotopy quotient denominator
if and only if that very arrow was quasi to begin with. Hence an
arbitrary representative of a denominator is still a true quasi;
no hidden choice of a quasi representative is needed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] (F : P k I)

theorem nativeKoszulHomotopyQuasi_map_iff31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeKoszulHomotopyQuasi31 F ((nativeKoszulHomotopyProjection31 F).map f) ↔ quasi31 F f := by
  constructor
  · intro h
    have hi := nativeKoszulHomotopyDerived_inverts31 F ((nativeKoszulHomotopyProjection31 F).map f) h
    rw [nativeKoszulHomotopyToDerived_map31] at hi
    exact (nativeKoszul_q31_isIso_iff_quasi31 F f).mp hi
  · exact (quasi31 F).map_mem_map (nativeKoszulHomotopyProjection31 F) f

#print axioms nativeKoszulHomotopyQuasi_map_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
