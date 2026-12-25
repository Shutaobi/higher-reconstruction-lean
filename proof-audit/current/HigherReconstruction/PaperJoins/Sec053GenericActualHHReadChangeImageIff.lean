import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare

/-! Changing only the coefficient read on fixed actual Hochschild
carriers commutes with the same literal phi on both sides. The two
chart-level phiStar-composition proofs need not be re-elaborated at
expanded unreduced Čech/native Γ carriers. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
universe u v w x y z q r
set_option autoImplicit false

/-- Seal the proposition on the abstract carriers before specializing. -/
def actualHHMarkedImageCondition53
    {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    {U : Type y} {V : Type z}
    (a : A ≃ C) (b : B ≃ D) (s : C ≃ D)
    (mA : C ≃ U) (mB : D ≃ V) (X : Set A) (Y : Set B) : Prop :=
  ((mA.symm.trans s).trans mB) '' ((a.trans mA) '' X) =
    (b.trans mB) '' Y

theorem actualHHReadChangeImageIff53
    {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    {U : Type y} {V : Type z} {U' : Type q} {V' : Type r}
    (a : A ≃ C) (b : B ≃ D) (s : C ≃ D)
    (oldA : C ≃ U) (oldB : D ≃ V)
    (newA : C ≃ U') (newB : D ≃ V')
    (X : Set A) (Y : Set B) :
    actualHHMarkedImageCondition53 a b s oldA oldB X Y ↔
    actualHHMarkedImageCondition53 a b s newA newB X Y := by
  let base := (a.trans s).trans b.symm
  have eo : ∀ t, ((oldA.symm.trans s).trans oldB) ((a.trans oldA) t) =
      (b.trans oldB) (base t) := by intro t; simp [base]
  have en : ∀ t, ((newA.symm.trans s).trans newB) ((a.trans newA) t) =
      (b.trans newB) (base t) := by intro t; simp [base]
  exact (actualMarkedImageIff53 (a.trans oldA) (b.trans oldB) base
    ((oldA.symm.trans s).trans oldB) eo X Y).trans
      (actualMarkedImageIff53 (a.trans newA) (b.trans newB) base
        ((newA.symm.trans s).trans newB) en X Y).symm

#print axioms actualHHReadChangeImageIff53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
