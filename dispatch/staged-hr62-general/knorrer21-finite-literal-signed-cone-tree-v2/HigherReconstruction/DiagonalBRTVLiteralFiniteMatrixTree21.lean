import HigherReconstruction.DiagonalBRTVFiniteClassRetractTree21
import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21

/-! Interpret the finite abstract syntax on the same original literal MF
table. The cone endpoint is its exact signed standard block, not an
arbitrary choice of a third object. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A}
private abbrev literalFiniteTreeTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalFiniteTreeTable21 φ f

abbrev LiteralFiniteMatrixTree21 (K X : Label f) :=
  (L₀).FiniteClassTree21 (fun {_ _} c => literalStandardConeOfClosed21 φ c) K X

theorem literalFiniteMatrixTree_ofGrSplit21 {K X Y : Label f} {n : ℤ}
    (e : (L₀).GrSplit X Y n) (h : Nonempty (LiteralFiniteMatrixTree21 φ K Y)) :
    Nonempty (LiteralFiniteMatrixTree21 φ K X) :=
  (L₀).finiteClassTree_ofGrSplit21 (fun {_ _} c => literalStandardConeOfClosed21 φ c) e h

theorem literalFiniteMatrixTree_ofStandardCone21 {K X Y : Label f}
    (c : (L₀).ZMap X Y 0)
    (hx : Nonempty (LiteralFiniteMatrixTree21 φ K X))
    (hy : Nonempty (LiteralFiniteMatrixTree21 φ K Y)) :
    Nonempty (LiteralFiniteMatrixTree21 φ K (literalStandardConeOfClosed21 φ c)) :=
  (L₀).finiteClassTree_ofStandardCone21 (fun {_ _} c => literalStandardConeOfClosed21 φ c) c hx hy

#print axioms LiteralFiniteMatrixTree21
#print axioms literalFiniteMatrixTree_ofGrSplit21
#print axioms literalFiniteMatrixTree_ofStandardCone21
end HigherReconstruction.PointRecovery.Morita.Z2
end
