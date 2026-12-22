import HigherReconstruction.DiagonalBRTVFiniteClosedRetractTree21
import HigherReconstruction.DiagonalBRTVLiteralFiniteMatrixTree21

/-! The given original literal matrix tree itself has closed retract data.
Every actual standard cone still has the same closed first arrow, and
reading the retract classes recovers precisely the given tree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A}
private abbrev literalFiniteClosedTreeTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalFiniteClosedTreeTable21 φ f

abbrev LiteralFiniteClosedMatrixTree21 (K Z : Label f) :=
  (L₀).FiniteClosedClassTree21 (fun {_ _} c => literalStandardConeOfClosed21 φ c) K Z

abbrev literalFiniteClosedMatrixTree_toClassTree21 {K Z : Label f} :
    LiteralFiniteClosedMatrixTree21 φ K Z → LiteralFiniteMatrixTree21 φ K Z :=
  (L₀).finiteClosedClassTree_toClassTree21 (fun {_ _} c => literalStandardConeOfClosed21 φ c)

theorem literalFiniteClosedMatrixTree_exists_sameClassTree21 {K Z : Label f}
    (t : LiteralFiniteMatrixTree21 φ K Z) :
    ∃ q : LiteralFiniteClosedMatrixTree21 φ K Z,
      literalFiniteClosedMatrixTree_toClassTree21 φ q = t :=
  (L₀).finiteClosedClassTree_exists_sameClassTree21
    (fun {_ _} c => literalStandardConeOfClosed21 φ c) t

#print axioms LiteralFiniteClosedMatrixTree21
#print axioms literalFiniteClosedMatrixTree_toClassTree21
#print axioms literalFiniteClosedMatrixTree_exists_sameClassTree21
end HigherReconstruction.PointRecovery.Morita.Z2
end
