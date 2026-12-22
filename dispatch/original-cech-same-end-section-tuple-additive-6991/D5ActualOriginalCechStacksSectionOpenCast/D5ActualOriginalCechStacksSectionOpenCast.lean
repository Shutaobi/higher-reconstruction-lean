import D5ActualOriginalEndSheafTopPositiveCoh

/-! Equality of two actual opens transports sections of the one
specified native sheaf. The restriction square is an equality of
these original presheaf maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def nativeActualCechOpenSectionAddCast {X : Scheme.{u}} (E : X.Modules)
    {V W : X.Opens} (h : V = W) :
    (chartSections V E : Type u) ≃+ (chartSections W E : Type u) := by
  cases h
  exact AddEquiv.refl _

theorem nativeActualCechOpenSectionAddCast_restrict {X : Scheme.{u}} (E : X.Modules)
    {V W V' W' : X.Opens} (hV : V = V') (hW : W = W')
    (r : W ⟶ V) (r' : W' ⟶ V') (x : chartSections V E) :
    nativeActualCechOpenSectionAddCast E hW (E.val.map r.op x) =
      E.val.map r'.op (nativeActualCechOpenSectionAddCast E hV x) := by
  subst V'
  subst W'
  have hr : r' = r := Subsingleton.elim _ _
  subst r'
  rfl

#print axioms nativeActualCechOpenSectionAddCast_restrict
end HigherReconstruction.D5ActualAffine
end
