import HigherReconstruction.PeifferJetCommon
import HigherReconstruction.PeifferCountField
import Mathlib.Data.Rat.Cast.CharZero

/-! The original coefficient field and the CF coefficient field meet
in a common characteristic-zero field over their canonical copies
of Q. The marked application needs neither a map l→k nor a closure
assumption on this common field. Its actual left inclusion also
supplies the published selector's Universal field datum. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small

variable (k l : Type) [Field k] [CharZero k] [Field l] [CharZero l]
set_option maxHeartbeats 1350000

structure CFCommonCoefficientField31 where
  L : Type
  [field : Field L]
  left : k →+* L
  right : l →+* L
  primeCommutes : left.comp (Rat.castHom k) = right.comp (Rat.castHom l)

attribute [instance] CFCommonCoefficientField31.field

theorem cfCommonCoefficientField_exists31 : Nonempty (CFCommonCoefficientField31 k l) := by
  letI : Algebra ℚ k := (Rat.castHom k).toAlgebra
  letI : Algebra ℚ l := (Rat.castHom l).toAlgebra
  obtain ⟨T⟩ := amalgamation ℚ k l
  exact ⟨⟨T.L,T.left,T.right,T.same⟩⟩

variable {k l}

theorem cfCommonCoefficientField_charZero31 (D : CFCommonCoefficientField31 k l) :
    CharZero D.L := by
  constructor
  intro a b h
  have h' : (a : k) = (b : k) := D.left.injective (by simpa only [map_natCast] using h)
  exact Nat.cast_injective h'

theorem cfCommonCoefficientField_primeCommutes31 (D : CFCommonCoefficientField31 k l) :
    D.left.comp (Rat.castHom k) = D.right.comp (Rat.castHom l) := D.primeCommutes

theorem cfCommonCoefficientField_universal31 (D : CFCommonCoefficientField31 k l) :
    Universal k D.L := by
  intro E _
  exact ⟨D.left.comp E.subtype⟩

theorem cfCommonCoefficientField_universalAlong31 {k₀ : Type} [Field k₀]
    (D : CFCommonCoefficientField31 k l) (ι : k₀ →+* k) : Universal k₀ D.L := by
  intro E _
  exact ⟨D.left.comp (ι.comp E.subtype)⟩

#print axioms cfCommonCoefficientField_exists31
#print axioms cfCommonCoefficientField_charZero31
#print axioms cfCommonCoefficientField_primeCommutes31
#print axioms cfCommonCoefficientField_universal31
#print axioms cfCommonCoefficientField_universalAlong31
end HigherReconstruction.ContactDescent.Small
