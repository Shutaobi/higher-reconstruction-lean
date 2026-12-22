import HigherReconstruction.HHBarMonoPalette
import HigherReconstruction.HHBarCharHExtNil
import HigherReconstruction.HHBarCharHExtDegree

/-! The chosen representative of an original CF palette element is short:
it is the actual nonzero unshifted wedge, not an extra bounded-basis
hypothesis or a different choice of exterior labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedCFFirstPaletteReprLength31 (a : P.S) :
    (P.repr a).length ≤ Fintype.card I := by
  by_contra h
  have hn : Fintype.card I < ((P.repr a).map (theta k)).length := by
    rw [List.length_map]
    omega
  have hnil (z : Exterior k I) (hz : z ∈ (P.repr a).map (theta k)) : IsNilpotent z := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact letter_nil (k:=k) i
  have hz : wedge k (P.repr a) = 0 := wedge_vanish _ hnil hn
  have ha : a.val = 0 := (P.word_eq a).symm.trans hz
  have hcoord := P.coefficient_self a
  rw [ha,map_zero] at hcoord
  exact zero_ne_one hcoord

#print axioms printedCFFirstPaletteReprLength31
end HigherReconstruction.ContactFormal.HKR.CF
