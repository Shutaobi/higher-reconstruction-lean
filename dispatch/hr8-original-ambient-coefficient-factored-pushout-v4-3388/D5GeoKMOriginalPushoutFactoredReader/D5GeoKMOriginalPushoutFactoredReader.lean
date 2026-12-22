import D5GeoKMNamedPrincipalLocalizationPushout

/-! An actual pushout coefficient-reader extended into a cocone
whose left input factors through a larger receiver. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPushoutFactoredReader
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
variable {R A B N Z : C}
variable {f : R ⟶ A} {g : R ⟶ B} {p : A ⟶ N} {m : B ⟶ N}
variable (P : IsPushout f g p m) (j : A ⟶ Z) (s : PushoutCocone (f ≫ j) g)

private theorem factoredReader_square :
    f ≫ (j ≫ s.inl) = g ≫ s.inr :=
  (Category.assoc f j s.inl).symm.trans s.condition

def pushoutFactoredReader : N ⟶ s.pt :=
  P.desc (j ≫ s.inl) s.inr (factoredReader_square j s)

theorem pushoutFactoredReader_left :
    p ≫ pushoutFactoredReader P j s = j ≫ s.inl :=
  P.inl_desc _ _ (factoredReader_square j s)

theorem pushoutFactoredReader_right :
    m ≫ pushoutFactoredReader P j s = s.inr :=
  P.inr_desc _ _ (factoredReader_square j s)

#print axioms pushoutFactoredReader_left
#print axioms pushoutFactoredReader_right
end HigherReconstruction.D5Contact.HROriginalPushoutFactoredReader
