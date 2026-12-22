import HigherReconstruction.OddRoofDG

/-! Read the genuine odd binary coefficient against the genuine even
binary coefficient on the same two exterior labels. The output is
shifted by the sum of the original q exponents. The suspension sign
and the crossing sign are kept separate; no second product is chosen. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def printedOddMuUncrossed31 (a b : P.S × ℤ) : Letters k (P.S × ℤ) :=
  shift (a.2+b.2) (double (mu₀ P [(a.1,0),(b.1,0)]))

theorem printedOddMuCross31 (a b : P.S × ℤ) :
    mu₁ P [a,b] =
      koszulSign k (cross true P.g [a,b]) • printedOddMuUncrossed31 P a b := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  have h₀ (x : P.S) : P.basic (x,0) = x.val := by
    rw [P.basic_eq]
    change period k 0 • x.val = x.val
    rw [show period k 0 = 1 from rfl,one_smul]
  have hμ : mu₀ P [(a,0),(b,0)] = koszulSign k (P.g a) • P.basic.repr (a.val*b.val) := by
    simp [mu₀,h₀,wt]
  rw [printedOddMuUncrossed31,hμ,map_smul,map_smul,mu₁,P.odd_eq,P.odd_eq]
  change koszulSign k (wt true P.g (a,i)) • P.odd.repr (side i a.val * side j b.val) = _
  rw [side_mul _ _ _ _ _ (P.repr_sign b),map_smul,← P.odd_translate]
  simp only [smul_smul,← koszulSign_add]
  have e : cross true P.g [(a,i),(b,j)] = i*P.g b := by
    simp [cross,origin,degree,step]
  rw [e,wt,step,one_mul]
  change koszulSign k ((P.g a+i)+i*(P.g b+1)) • _ =
    koszulSign k (i*P.g b+P.g a) • _
  rw [show (P.g a+i)+i*(P.g b+1) = i*P.g b+P.g a+2*i by ring,
    HigherReconstruction.BarDesuspension.sign_even]

#print axioms printedOddMuCross31
end HigherReconstruction.ContactFormal.HKR
