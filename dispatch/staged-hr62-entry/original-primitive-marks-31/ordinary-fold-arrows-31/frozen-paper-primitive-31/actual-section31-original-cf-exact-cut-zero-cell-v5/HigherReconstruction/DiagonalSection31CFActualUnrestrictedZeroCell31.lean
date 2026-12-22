import HigherReconstruction.DiagonalNormalFilteredFirst

/-! Read the specific original signed coefficient of a zero cut cell,
before the dependency-heavy actual slice coordinates are introduced. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {n : ℕ}

theorem signedSection_cell_zero31 (P : Palette k I) (d : ℤ)
    (v : Fin n → P.S × ℤ) (z : P.S × ℤ)
    (c : cellFunction (regular (evenBar k I)) I n d) (hc : c = 0) :
    koszulSign k d * P.basic.repr
      ((CF.signedSection P d c).val (letterTensor (P.basic ∘ v))) z = 0 := by
  subst c
  rw [(CF.signedSection (n:=n) P d).map_zero,Submodule.coe_zero,LinearMap.zero_apply,
    map_zero,Finsupp.zero_apply,mul_zero]

#print axioms signedSection_cell_zero31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
