import HigherReconstruction.DiagonalStrictDefect

/-! # A contraction on the full word coalgebras from a unary contraction alone -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)
namespace Splitting
variable {f : StrictDG D E} (S : Splitting f)


def contraction : BarArrow.Contraction f.arrow where
  G := (diagonal S.G).toLinearMap
  H := S.H
  retract := S.retract
  annihilate := S.annihilate
  coal := power_coal _
  gradeF := graded_power f.f f.grade
  gradeG := graded_power S.G S.gradeG
  gradeH := S.shift
  letterF := power_letters _
  letterG := power_letters _
  letterH := S.letterH
  shortX := filtered_bar D
  shortY := filtered_bar E
  shortF := fun {_ _} hx => diagonal_short f.f hx
  shortG := fun {_ _} hx => diagonal_short S.G hx
  shortH := fun {_ _} hx => S.filtered hx
  hom := S.unary
  hom_filter := fun {_ _} hx => S.hom_filter hx

#print axioms contraction
end Splitting
end StrictDG
end HigherReconstruction.Characteristic
end
