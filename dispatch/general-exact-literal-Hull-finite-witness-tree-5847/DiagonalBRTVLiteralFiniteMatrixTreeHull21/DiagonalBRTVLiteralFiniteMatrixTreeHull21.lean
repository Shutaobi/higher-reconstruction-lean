import HigherReconstruction.DiagonalBRTVLiteralFiniteMatrixTree21
import HigherReconstruction.DiagonalBRTVLiteralNativeStandardHull21

/-! The same literal closed arrow determines the one canonical cone node.
A matched ambient third label is recovered by a genuine graded retraction.
No Test or representability predicate is retained in the tree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A}
private abbrev literalFiniteTreeHullTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalFiniteTreeHullTable21 φ f

theorem literalFiniteMatrixTree_ofSameClosedCone21 {K X Y Z : Label f}
    (c : (L₀).ZMap X Y 0) (hc : Table.HasCone c Z)
    (hx : LiteralFiniteMatrixTree21 φ K X) (hy : LiteralFiniteMatrixTree21 φ K Y) :
    Nonempty (LiteralFiniteMatrixTree21 φ K Z) := by
  obtain ⟨t,e,ht⟩ := hc
  obtain ⟨m⟩ := (literalStandardTestOfClosed21 φ c).match_of_sameClosed31 t
    (e.trans (literalStandardTestOfClosed_first21 φ c).symm)
    (literalStandardTestOfClosed_represents21 φ c) ht
  exact (L₀).finiteClassTree_ofMatchedCone21
    (fun {_ _} c => literalStandardConeOfClosed21 φ c) c m hx hy

theorem literalFiniteMatrixTree_ofHull21 {K X : Label f} (h : (L₀).Hull K X) :
    Nonempty (LiteralFiniteMatrixTree21 φ K X) :=
  ((literalNativeHull_iff_standardCones21 φ K X).mp h)
    (fun Z => Nonempty (LiteralFiniteMatrixTree21 φ K Z))
    (fun {_ _ _} e hx => literalFiniteMatrixTree_ofGrSplit21 φ e hx)
    (fun {_ _} c hx hy => literalFiniteMatrixTree_ofStandardCone21 φ c hx hy)
    ((L₀).finiteClassTree_nonempty_seed21 (fun {_ _} c => literalStandardConeOfClosed21 φ c) K)

theorem literalFiniteMatrixTree_toHull21 {K X : Label f}
    (t : LiteralFiniteMatrixTree21 φ K X) : (L₀).Hull K X :=
  (L₀).finiteClassTree_toHull21 (fun {_ _} c => literalStandardConeOfClosed21 φ c)
    (fun {_ _} c => literalStandardCone_hasCone21 φ c) t

#print axioms literalFiniteMatrixTree_ofSameClosedCone21
#print axioms literalFiniteMatrixTree_ofHull21
#print axioms literalFiniteMatrixTree_toHull21
end HigherReconstruction.PointRecovery.Morita.Z2
end
