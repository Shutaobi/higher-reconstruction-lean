import HigherReconstruction.GZCore
import HigherReconstruction.GZPathCofinal

/-! Degreewise comparison of the two actual path-coordinate cutoff systems.
No rearrangement into a product over all degrees is used. -/
namespace HigherReconstruction.PCDual.GZ.PathCofinal

open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedPathProduct HigherReconstruction.CompletedQuotient

universe u v
variable {I J : Type u} {k : Type v} (q : GradedQuiver I J)

abbrev VirtualPath (n : ℕ) := {p : (gamma q).Path // wordDegree (gamma q) p.arrows = n}

def AllAgreement (n r : ℕ) (x y : VirtualPath q n → k) : Prop :=
  ∀ p, p.val.arrows.length < r → x p = y p

def OrdinaryAgreement (n r : ℕ) (x y : VirtualPath q n → k) : Prop :=
  ∀ p, ordinaryCount (gamma q).deg p.val.arrows < r → x p = y p

theorem all_to_ordinary {n r : ℕ} {x y : VirtualPath q n → k}
    (h : AllAgreement q n (r+n) x y) : OrdinaryAgreement q n r x y := by
  intro p hp
  apply h
  by_contra! hl
  have H := (cutoff_inclusion (gamma q).deg p.val.arrows r n p.property).1 hl
  exact (Nat.not_le_of_lt hp) H

theorem ordinary_to_all {n r : ℕ} {x y : VirtualPath q n → k}
    (h : OrdinaryAgreement q n r x y) : AllAgreement q n r x y := by
  intro p hp
  exact h p (lt_of_le_of_lt (ordinary_le_length (gamma q).deg p.val.arrows) hp)

#print axioms all_to_ordinary
#print axioms ordinary_to_all
end HigherReconstruction.PCDual.GZ.PathCofinal
