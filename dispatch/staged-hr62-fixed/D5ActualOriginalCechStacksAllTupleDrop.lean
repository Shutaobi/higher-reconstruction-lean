import D5ActualOriginalCechStacksOrderedWindow

/-! Deleting a position of an arbitrary, possibly repeated, tuple
is the inclusion of the same original tuple intersection. On the
strictly increasing tuples it is the existing verified face map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechAllTupleDrop {n : ℕ} (t : Fin ((n + 1) + 1) → Fin 6)
    (j : Fin ((n + 1) + 1)) : nativeD5OriginalCechTupleOpen K t ⟶
      nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove) :=
  homOfLE (by
    unfold nativeD5OriginalCechTupleOpen
    apply Finset.le_inf
    intro k _
    exact Finset.inf_le (Finset.mem_univ (j.succAbove k)))

theorem nativeD5OriginalCechAllTupleDrop_ordered {n : ℕ} (t : StacksIncreasingIndex 6 (n + 1))
    (j : Fin ((n + 1) + 1)) :
    nativeD5OriginalCechAllTupleDrop K t j = nativeD5OriginalCechTupleDrop K t j :=
  Subsingleton.elim _ _

#print axioms nativeD5OriginalCechAllTupleDrop
#print axioms nativeD5OriginalCechAllTupleDrop_ordered
end HigherReconstruction.D5ActualAffine
end
