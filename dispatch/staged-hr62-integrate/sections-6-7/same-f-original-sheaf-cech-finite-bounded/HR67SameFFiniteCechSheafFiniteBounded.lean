import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Data.Fintype.Card

/-! Finite boundedness on the original increasing Čech complex. A
degree n slot requires n+1 distinct indices of the actual finite cover.
Above that bound the chosen sheaf product itself is a zero object. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

theorem nativeSameFFiniteStructureCechSheafCochains_isZero_of_size_le
    (X : Scheme.{u}) [CompactSpace X] (n : ℕ)
    (hn : nativeSameFFiniteAffineSize X ≤ n) :
    IsZero (nativeSameFFiniteStructureCechSheafCochains X n) := by
  apply (IsZero.iff_id_eq_zero (nativeSameFFiniteStructureCechSheafCochains X n)).2
  apply Pi.hom_ext
  intro q
  have hq : n + 1 ≤ nativeSameFFiniteAffineSize X := by
    calc
      n + 1 = q.val.card := q.property.symm
      _ ≤ nativeSameFFiniteAffineSize X := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ q.val
  exact (Nat.not_succ_le_self n (hq.trans hn)).elim

#print axioms nativeSameFFiniteStructureCechSheafCochains_isZero_of_size_le
end HigherReconstruction.D5ActualAffine
end
