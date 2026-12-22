import HigherReconstruction.DiagonalSection31OriginalOneBraceScalarCuts31
import HigherReconstruction.DiagonalSection31PrintedOddMuCutCharge31
import HigherReconstruction.DiagonalSection31PrintedOddMuCutScalarPhase31

/-! On one given polynomial symbol, evaluate the actual single odd
brace with the actual binary multiplication. This is the original
finite list of cuts at every word length, with all nonbinary middle
blocks vanishing because the actual inner operator is binary. It is
not a verification of all Taylor equations. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped BigOperators
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedOddHalfSymbolNativeMuAllSlots31
    (out : List P.S → P.S) (shift : List P.S → ℤ)
    (F : List P.S → MvPolynomial ℕ k) (w : List (P.S × ℤ)) (y : P.S × ℤ) :
    brace (wt true P.g) (printedOddHalfSingleSymbol31 P.g out shift F) [(1,mu₁ P)] w y =
      ((allCuts w).map fun s =>
        match s.2.1 with
        | [a,b] => ∑ z ∈ (mu₁ P [a,b]).support,
            koszulSign k (cross true P.g w + origin P.g s.1) *
              (printedOddMuUncrossed31 P a b) z *
              printedOddHalfUnsigned31 out shift F ((s.1 ++ z::s.2.2).map Prod.fst) (charge true w)
                (printedOddHalfWordArgs31 s.1 ++
                  (((a.2:k)/2 + (b.2:k)/2) :: printedOddHalfWordArgs31 s.2.2)) y
        | _ => 0).sum := by
  rw [originalOneBraceScalarCuts31]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ hc
  match m with
  | [] | [_] | _::_::_::_ => simp [mu₁]
  | [a,b] =>
    simp only [one_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have hcharge : charge true (l ++ z::r) = charge true w := by
      simpa only [List.cons_append,List.nil_append] using printedOddNativeMuCutCharge31 P hc hz
    rw [printedOddHalfSingleSymbol_at31,
      hcharge,
      printedOddMuCutHalfArgs31 P l r a b z hz,
      ← printedOddMuCutScalarPhase31 P hc hz]
    ring

#print axioms printedOddHalfSymbolNativeMuAllSlots31
end HigherReconstruction.ContactFormal.HKR
