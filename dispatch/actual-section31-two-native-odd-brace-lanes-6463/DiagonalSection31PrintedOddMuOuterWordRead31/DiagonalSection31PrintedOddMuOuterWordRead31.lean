import HigherReconstruction.DiagonalSection31PrintedOddMuUncrossed31
import HigherReconstruction.DiagonalSection31PrintedOddProductExponent31
import HigherReconstruction.DiagonalSection31PrintedOddHalfSymbolSupport31

/-! All-word read of the same original Clifford multiplication,
including the actual arity-two support and the output Laurent charge
when a half-power symbol is inserted inside it. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def printedOddMuUncrossedWord31 : Co k (P.S × ℤ)
  | [a,b] => printedOddMuUncrossed31 P a b
  | _ => 0

theorem printedOddMuWordRead31 (w : List (P.S × ℤ)) :
    mu₁ P w = koszulSign k (cross true P.g w) • printedOddMuUncrossedWord31 P w := by
  match w with
  | [a,b] => exact printedOddMuCross31 P a b
  | [] | [_] | _::_::_::_ => simp [mu₁,printedOddMuUncrossedWord31]

theorem printedOddMuSupportedWord31 (w : List (P.S × ℤ)) (y : P.S × ℤ)
    (h : y ∈ (mu₁ P w).support) : w.length = 2 ∧ y.2 = charge true w := by
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₁] at h
  | [a,b] =>
    have hy : y ∈ (P.odd.repr (P.odd a * P.odd b)).support := by
      change y ∈ (koszulSign k (wt true P.g a) • P.odd.repr (P.odd a * P.odd b)).support at h
      exact Finsupp.support_smul h
    refine ⟨rfl,?_⟩
    simpa [charge,step] using printedOddProductExponent31 P a b y hy

theorem printedOddOuterMuHalfSlotSupport31
    (out : List P.S → P.S) (shift : List P.S → ℤ)
    {w l b r : List (P.S × ℤ)} (hc : (l,b,r) ∈ allCuts w) {y : P.S × ℤ}
    (hy : y ∈ (mu₁ P (l ++ (printedOddHalfSymbolOutput31 out shift b)::r)).support) :
    l.length+r.length = 1 ∧ y.2 = charge true w+2*shift (b.map Prod.fst) := by
  let z := printedOddHalfSymbolOutput31 out shift b
  have h := printedOddMuSupportedWord31 P (l ++ z::r) y hy
  refine ⟨?_,?_⟩
  · have ht := h.1
    simp only [List.length_append,List.length_cons] at ht
    omega
  · have hz : charge true [z] = charge true b+2*shift (b.map Prod.fst) := by
      simp [z,printedOddHalfSymbolOutput31,charge,step]
    rw [h.2,← cuts_eq hc,
      show l ++ z::r = l ++ ([z] ++ r) from rfl,
      charge_append true l ([z] ++ r),charge_append true [z] r,
      charge_append true l (b ++ r),charge_append true b r,hz]
    ring

#print axioms printedOddMuWordRead31
#print axioms printedOddMuSupportedWord31
#print axioms printedOddOuterMuHalfSlotSupport31
end HigherReconstruction.ContactFormal.HKR
