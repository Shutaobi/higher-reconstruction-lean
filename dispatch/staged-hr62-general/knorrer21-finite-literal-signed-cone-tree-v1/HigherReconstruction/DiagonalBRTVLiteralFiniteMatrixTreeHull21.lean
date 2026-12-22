import HigherReconstruction.DiagonalBRTVLiteralFiniteMatrixTree21
import HigherReconstruction.DiagonalBRTVLiteralNativeStandardHull21

/-! Read finite native Hull evidence by the actual signed standard
blocks, never by descending a Yoneda representability proof. The
local cone step keeps the original closed f and adds a genuine
degree-zero retract from the matched standard third label. -/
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
  exact ⟨.gradedRetract 0 (Table.degreeZero m.g) (Table.degreeZero m.f) m.fg
    (.standardCone c hx hy)⟩

theorem literalFiniteMatrixTree_ofHull21 {K X : Label f} (h : (L₀).Hull K X) :
    Nonempty (LiteralFiniteMatrixTree21 φ K X) :=
  ((literalNativeHull_iff_standardCones21 φ K X).mp h)
    (fun Z => Nonempty (LiteralFiniteMatrixTree21 φ K Z))
    (fun {_ _ _} e hx => literalFiniteMatrixTree_ofGrSplit21 φ e hx)
    (fun {_ _} c hx hy => literalFiniteMatrixTree_ofStandardCone21 φ c hx hy)
    ⟨.seed⟩

theorem literalFiniteMatrixTree_toHull21 {K X : Label f}
    (t : LiteralFiniteMatrixTree21 φ K X) : (L₀).Hull K X := by
  induction t with
  | seed => exact .base
  | gradedRetract n i p eq _ ih => exact .summand (n:=n) ⟨i,p,eq⟩ ih
  | standardCone c _ _ hx hy =>
    obtain ⟨T,_,hT⟩ := literalStandardCone_hasCone21 φ c
    exact .cone ⟨T,hT⟩ hx hy

#print axioms literalFiniteMatrixTree_ofSameClosedCone21
#print axioms literalFiniteMatrixTree_ofHull21
#print axioms literalFiniteMatrixTree_toHull21
end HigherReconstruction.PointRecovery.Morita.Z2
end
