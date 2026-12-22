import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21
import HigherReconstruction.DiagonalBRTVNativeTestPostMatchCheck31

/-! Keep the original standard Test of the given closed a.
An actual native Match from its original third object gives a
represented Test at the prescribed target label with the same
closed a, not merely a homologous first arrow. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalStandardFixedFirstMatchTable21 (φ : k →+* A) (f : A) :=
  (literal φ f).dg
local notation "L₀" => literalStandardFixedFirstMatchTable21 φ f
variable {Q T W : Label f}

theorem literalStandardClosed_hasConeAtMatchedTarget21
    (a : (L₀).ZMap Q T 0) (m : (L₀).Match (literalStandardConeOfClosed21 φ a) W) :
    Table.HasCone a W := by
  let t := literalStandardTestOfClosed21 φ a
  have ht : t.represents := literalStandardTestOfClosed_represents21 φ a
  exact ⟨t.postMatchTarget31 m, (t.postMatchTarget_first31 m).trans
      (literalStandardTestOfClosed_first21 φ a), t.postMatchTarget_represents31 m ht⟩

#print axioms literalStandardClosed_hasConeAtMatchedTarget21
end HigherReconstruction.PointRecovery.Morita.Z2
end
