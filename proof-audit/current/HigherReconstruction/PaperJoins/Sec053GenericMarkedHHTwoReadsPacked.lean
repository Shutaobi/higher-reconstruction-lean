import HigherReconstruction.PaperJoins.Sec053GenericActualHHReadChangeImageIff

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
universe u
set_option autoImplicit false

/-- Keep the two readings of ONE marked HH carrier opaque to the
two-sided specialization; all relevant type equalities are settled
on the individual side. -/
structure ActualHHMarkedTwoReads53 (A : Type u) where
  B : Type u
  U : Type u
  V : Type u
  mark : A ≃ B
  old : B ≃ U
  native : B ≃ V

theorem ActualHHMarkedTwoReads53.changeCondition
    {A C : Type u} (L : ActualHHMarkedTwoReads53 A)
    (R : ActualHHMarkedTwoReads53 C) (s : L.B ≃ R.B)
    (X : Set A) (Y : Set C) :
    actualHHMarkedImageCondition53 L.mark R.mark s L.old R.old X Y ↔
    actualHHMarkedImageCondition53 L.mark R.mark s L.native R.native X Y :=
  actualHHReadChangeImageIff53 L.mark R.mark s L.old R.old L.native R.native X Y

#print axioms ActualHHMarkedTwoReads53.changeCondition
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
