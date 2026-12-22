import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawClassMapAt31

/-! Use the fixed raw Hom carrier first, not definitional equality between
two surjectivity propositions. The map is the original one-layer H⁰ map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

theorem nativeAllKoszulRawMapAt_hits31 {A B : KoszulBounded31 F} (x : (L).Hom A B 0) :
    ∃ f : A ⟶ B, nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f = x := by
  obtain ⟨f, hf⟩ := nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B) x
  exact ⟨f, (nativeAllKoszulRawMapAt_read31 (A:=A) (B:=B) f).trans hf⟩

#print axioms nativeAllKoszulRawMapAt_hits31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
