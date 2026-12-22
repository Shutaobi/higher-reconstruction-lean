import D5ActualAtlasSectionsRestriction
import Mathlib.Algebra.Exact
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! A literal section equalizer for the same given sheaf and cover.
The section types in the two rows are not replaced by abstract kernel
objects. The hypotheses check exactly which linear maps read the actual
restrictions, separately from any choice of scalar tower. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}}

theorem nativeActualSectionCover_injective_exact
    {B : Type u} [CommSemiring B] {I : Type v}
    (Q : X.Opens) (V : I → X.Opens) (inQ : ∀ i, V i ≤ Q)
    (cover : Q ≤ ⨆ i, V i) (T : X.Modules)
    [Module B (chartSections Q T)]
    [∀ i, Module B (chartSections (V i) T)]
    [∀ p : I × I, Module B (chartSections (V p.1 ⊓ V p.2) T)]
    (r : chartSections Q T →ₗ[B] (∀ i, chartSections (V i) T))
    (d : (∀ i, chartSections (V i) T) →ₗ[B] (∀ p : I × I, chartSections (V p.1 ⊓ V p.2) T))
    (readRestriction : ∀ x i,
      r x i = nativeActualSectionsRestriction Q (V i) (inQ i) T x)
    (readDifference : ∀ x p,
      d x p = nativeActualSectionsRestriction (V p.1) (V p.1 ⊓ V p.2) inf_le_left T (x p.1) -
        nativeActualSectionsRestriction (V p.2) (V p.1 ⊓ V p.2) inf_le_right T (x p.2)) :
    Function.Injective r ∧ Function.Exact r d := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  let inc (i : I) : V i ⟶ Q := homOfLE (inQ i)
  constructor
  · intro x y e
    apply F.eq_of_locally_eq' V Q inc cover x y
    intro i
    exact (readRestriction x i).symm.trans ((congrFun e i).trans (readRestriction y i))
  · intro v
    constructor
    · intro closed
      have compatible : TopCat.Presheaf.IsCompatible F.val V v := by
        intro i j
        have zero := congrFun closed (i, j)
        change d v (i, j) = 0 at zero
        rw [readDifference] at zero
        exact sub_eq_zero.mp zero
      obtain ⟨x, hx, _⟩ := F.existsUnique_gluing' V Q inc cover v compatible
      exact ⟨x, funext fun i => (readRestriction x i).trans (hx i)⟩
    · rintro ⟨x, rfl⟩
      funext p
      change d (r x) p = 0
      let W := V p.1 ⊓ V p.2
      let h₁ : W ≤ V p.1 := inf_le_left
      let h₂ : W ≤ V p.2 := inf_le_right
      have first := nativeActualSectionsRestriction_comp_apply Q (V p.1) W (inQ p.1) h₁ T x
      have second := nativeActualSectionsRestriction_comp_apply Q (V p.2) W (inQ p.2) h₂ T x
      have same :
          nativeActualSectionsRestriction (V p.1) W h₁ T (r x p.1) =
            nativeActualSectionsRestriction (V p.2) W h₂ T (r x p.2) := by
        rw [readRestriction x p.1, readRestriction x p.2]
        exact first.symm.trans second
      exact (readDifference (r x) p).trans (sub_eq_zero.mpr same)

#print axioms nativeActualSectionCover_injective_exact
end HigherReconstruction.D5ActualAffine
end
