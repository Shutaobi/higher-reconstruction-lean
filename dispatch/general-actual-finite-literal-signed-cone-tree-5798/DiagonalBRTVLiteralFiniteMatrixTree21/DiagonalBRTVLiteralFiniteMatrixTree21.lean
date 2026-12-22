import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21

/-! Finite syntax on the actual literal matrix labels. A cone node
stores its original closed first arrow and builds the signed standard
Factor on that arrow. A retract node stores graded classes and the
actual retraction equation. There is no field of arbitrary Yoneda
tests, and the choice of closed retract representatives is a separate
refinement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A}
private abbrev literalFiniteTreeTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalFiniteTreeTable21 φ f

inductive LiteralFiniteMatrixTree21 (K : Label f) : Label f → Type (max u (v+1))
  | seed : LiteralFiniteMatrixTree21 K K
  | gradedRetract {X Y : Label f} (n : ℤ)
      (i : (L₀).Hom X Y n) (p : (L₀).Hom Y X (-n))
      (retract : (L₀).comp (neg_add_cancel n) p i = (L₀).ident X)
      (child : LiteralFiniteMatrixTree21 K Y) :
      LiteralFiniteMatrixTree21 K X
  | standardCone {X Y : Label f} (c : (L₀).ZMap X Y 0)
      (left : LiteralFiniteMatrixTree21 K X) (right : LiteralFiniteMatrixTree21 K Y) :
      LiteralFiniteMatrixTree21 K (literalStandardConeOfClosed21 φ c)

theorem literalFiniteMatrixTree_ofGrSplit21 {K X Y : Label f} {n : ℤ}
    (e : (L₀).GrSplit X Y n) (h : Nonempty (LiteralFiniteMatrixTree21 φ K Y)) :
    Nonempty (LiteralFiniteMatrixTree21 φ K X) := by
  obtain ⟨i,p,eq⟩ := e
  obtain ⟨t⟩ := h
  exact ⟨.gradedRetract n i p eq t⟩

theorem literalFiniteMatrixTree_ofStandardCone21 {K X Y : Label f}
    (c : (L₀).ZMap X Y 0)
    (hx : Nonempty (LiteralFiniteMatrixTree21 φ K X))
    (hy : Nonempty (LiteralFiniteMatrixTree21 φ K Y)) :
    Nonempty (LiteralFiniteMatrixTree21 φ K (literalStandardConeOfClosed21 φ c)) := by
  obtain ⟨t⟩ := hx
  obtain ⟨u⟩ := hy
  exact ⟨.standardCone c t u⟩

#print axioms LiteralFiniteMatrixTree21
#print axioms literalFiniteMatrixTree_ofGrSplit21
#print axioms literalFiniteMatrixTree_ofStandardCone21
end HigherReconstruction.PointRecovery.Morita.Z2
end
