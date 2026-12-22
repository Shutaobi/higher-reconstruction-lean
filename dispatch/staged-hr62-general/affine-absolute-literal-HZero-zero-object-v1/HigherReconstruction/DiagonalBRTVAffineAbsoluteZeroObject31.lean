import HigherReconstruction.DiagonalBRTVAffineAbsoluteGenerator31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroLinear31

/-! Express the true zero-identity result as a zero object in the
very original literal H⁰ category, with its actual zero morphisms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
open CategoryTheory CategoryTheory.Limits
universe u v
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {f : R}

theorem epLiteralFiniteContract_isZero31 {φ : k →+* R} {T : FiniteMF R f}
    (U : epLiteralFiniteContract31 φ T) :
    IsZero (⟨ULift.up U.matrix⟩ : Table.OriginalHZeroObj31 (literal φ f).dg) :=
  (IsZero.iff_id_eq_zero _).2 (epLiteralFiniteContract_identZero31 U)

#print axioms epLiteralFiniteContract_isZero31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
