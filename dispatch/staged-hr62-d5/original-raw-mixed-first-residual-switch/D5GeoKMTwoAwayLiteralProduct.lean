import HROriginalKMTwoAway

/-! Two successively inverted actual elements are localization at the
literal product. Both comparison maps read the starting ring, not
a chosen abstract presentation of either target. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalKMTwoAway

universe u
variable {R : Type u} [CommRing R] (a b : R)

abbrev MulAway := Localization.Away (a * b)

private theorem mulAway_left_unit : IsUnit (algebraMap R (MulAway a b) a) :=
  IsLocalization.Away.isUnit_of_dvd (S := MulAway a b) (a * b) ⟨b, rfl⟩

private theorem mulAway_right_unit : IsUnit (algebraMap R (MulAway a b) b) :=
  IsLocalization.Away.isUnit_of_dvd (S := MulAway a b) (a * b) ⟨a, mul_comm a b⟩

private def firstIntoMul : Localization.Away a →+* MulAway a b :=
  IsLocalization.Away.lift (S := Localization.Away a) (g := algebraMap R (MulAway a b)) a (mulAway_left_unit a b)

private theorem firstIntoMul_base (z : R) :
    firstIntoMul a b (algebraMap R (Localization.Away a) z) = algebraMap R (MulAway a b) z :=
  IsLocalization.Away.lift_eq _ _ _

private theorem firstIntoMul_second_unit : IsUnit (firstIntoMul a b (algebraMap R (Localization.Away a) b)) := by
  rw [firstIntoMul_base]
  exact mulAway_right_unit a b

private def twiceToMul : Twice a b →+* MulAway a b :=
  IsLocalization.Away.lift (S := Twice a b) (g := firstIntoMul a b)
    (algebraMap R (Localization.Away a) b) (firstIntoMul_second_unit a b)

private theorem twiceToMul_base (z : R) : twiceToMul a b (base a b z) = algebraMap R (MulAway a b) z := by
  change twiceToMul a b (algebraMap (Localization.Away a) (Twice a b) (algebraMap R (Localization.Away a) z)) = _
  rw [twiceToMul, IsLocalization.Away.lift_eq, firstIntoMul_base]

private theorem twiceProduct_unit : IsUnit (base a b (a * b)) := by
  have ha : IsUnit (base a b a) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map
      (algebraMap (Localization.Away a) (Twice a b))
  have hb : IsUnit (base a b b) :=
    IsLocalization.Away.algebraMap_isUnit (S := Twice a b) (algebraMap R (Localization.Away a) b)
  rw [map_mul]
  exact ha.mul hb

private def mulToTwice : MulAway a b →+* Twice a b :=
  IsLocalization.Away.lift (S := MulAway a b) (g := base a b) (a * b) (twiceProduct_unit a b)

private theorem mulToTwice_base (z : R) : mulToTwice a b (algebraMap R (MulAway a b) z) = base a b z :=
  IsLocalization.Away.lift_eq _ _ _

private theorem throughTwice :
    (twiceToMul a b).comp (mulToTwice a b) = RingHom.id (MulAway a b) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a * b))
  apply RingHom.ext
  intro z
  change twiceToMul a b (mulToTwice a b (algebraMap R (MulAway a b) z)) = algebraMap R (MulAway a b) z
  rw [mulToTwice_base, twiceToMul_base]

private theorem throughMul :
    (mulToTwice a b).comp (twiceToMul a b) = RingHom.id (Twice a b) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Localization.Away a) b))
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  intro z
  change mulToTwice a b (twiceToMul a b (base a b z)) = base a b z
  rw [twiceToMul_base, mulToTwice_base]

def twiceMulEquiv : Twice a b ≃+* MulAway a b :=
  RingEquiv.ofRingHom (twiceToMul a b) (mulToTwice a b) (throughTwice a b) (throughMul a b)

theorem twiceMulEquiv_base (z : R) : twiceMulEquiv a b (base a b z) = algebraMap R (MulAway a b) z :=
  twiceToMul_base a b z

theorem twiceMulEquiv_symm_base (z : R) :
    (twiceMulEquiv a b).symm (algebraMap R (MulAway a b) z) = base a b z :=
  mulToTwice_base a b z

#print axioms twiceMulEquiv_base
#print axioms twiceMulEquiv_symm_base

end HigherReconstruction.D5Contact.HROriginalKMTwoAway
