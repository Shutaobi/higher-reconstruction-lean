import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31
import Mathlib.CategoryTheory.Equivalence

/-! Forgetting the actual Hom lift is an ordinary equivalence,
so existence of an equivalence for the same lifted dg Fold can
be checked after that exact descent, not against a new target. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w t z
variable {k : Type u} [Field k] {S : Type w}
variable (T : Table.{u,v,w} k S)

def liftTableHZeroDownUp31 :
    liftTableHZeroDown31 T ⋙ liftTableHZeroUp31 T ≅ 𝟭 (Table.OriginalHZeroObj31 (liftTable T)) :=
  NatIso.ofComponents (fun A => Iso.refl A) (by
    intro A B x
    let J := liftTableHZeroDown31 T ⋙ liftTableHZeroUp31 T
    have hr : J.map x ≫ 𝟙 (J.obj B) = J.map x := CategoryTheory.Category.comp_id _
    have hl : 𝟙 A ≫ x = x := CategoryTheory.Category.id_comp _
    have hm : J.map x = x := (liftHZeroEquiv31 T A.val B.val).apply_symm_apply x
    exact hr.trans (hm.trans hl.symm))

def liftTableHZeroEquivalence31 :
    Table.OriginalHZeroObj31 T ≌ Table.OriginalHZeroObj31 (liftTable T) :=
  CategoryTheory.Equivalence.mk (liftTableHZeroUp31 T) (liftTableHZeroDown31 T)
    (liftTableHZeroUpDown31 T).symm (liftTableHZeroDownUp31 T)

theorem isEquivalence_of_liftTableHZeroDown31 {C : Type t} [CategoryTheory.Category.{z} C]
    (J : C ⥤ Table.OriginalHZeroObj31 (liftTable T))
    (h : (J ⋙ liftTableHZeroDown31 T).IsEquivalence) : J.IsEquivalence := by
  letI : (J ⋙ liftTableHZeroDown31 T).IsEquivalence := h
  letI : (liftTableHZeroDown31 T).IsEquivalence := (liftTableHZeroEquivalence31 T).isEquivalence_inverse
  exact Functor.isEquivalence_of_comp_right J (liftTableHZeroDown31 T)

#print axioms liftTableHZeroDownUp31
#print axioms liftTableHZeroEquivalence31
#print axioms isEquivalence_of_liftTableHZeroDown31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
