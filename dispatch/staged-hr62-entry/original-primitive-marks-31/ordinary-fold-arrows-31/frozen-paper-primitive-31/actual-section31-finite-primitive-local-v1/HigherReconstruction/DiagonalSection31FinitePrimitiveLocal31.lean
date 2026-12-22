import HigherReconstruction.DiagonalSection31FiniteHZeroFitting31
import HigherReconstruction.DiagonalPointIdeal

/-! Locality for the original finite nonzero H-zero ring with no
nontrivial idempotents. No residue-field, commutativity, or extra
geometric hypothesis is required. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.H0

universe u v
variable {k : Type u} [Field k] (D : DiagonalDGA.Algebra.{u,v} k)
  [Module.Finite k (H0 D)]

theorem finite_hZero_local_of_primitive_image31
    (h₁ : (1 : H0 D) ≠ 0)
    (h : ∀ v : H0 D, v*v=v → v=0 ∨ v=1) :
    IsLocalRing (H0 D) := by
  letI : Nontrivial (H0 D) := ⟨1,0,h₁⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases finite_hZero_unit_or_nilpotent31 D h x with u|n
  · exact Or.inl u
  · right
    have w : IsUnit ((-x) + (1 : H0 D)) :=
      n.neg.isUnit_add_right_of_commute isUnit_one (Commute.one_right _)
    simpa only [sub_eq_add_neg,add_comm] using w

#print axioms finite_hZero_local_of_primitive_image31
end HigherReconstruction.DiagonalDGA.H0
end
