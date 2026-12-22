import HigherReconstruction.DiagonalSection31PrintedOddHalfSymbolNativeMuSum31
import HigherReconstruction.DiagonalSection31PrintedOddNativeMuOuterHalfSum31
import HigherReconstruction.OddRoofLinear

/-! Combine the two native finite-cut evaluations on exactly the same
given half-power symbol. This is the actual suspended Hochschild
differential at each original output letter, not a comparison with a
different complex, and not a vanishing or a higher Taylor identity. -/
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

def printedOddHalfOuterRows31 (out : List P.S → P.S) (shift : List P.S → ℤ)
    (F : List P.S → MvPolynomial ℕ k) (p : ℤ) (w : List (P.S × ℤ)) :
    Letters k (P.S × ℤ) :=
  ((allCuts w).map fun x => koszulSign k (cross true P.g w + p*origin P.g x.1) •
    (printedOddHalfSymbolScalar31 F x.2.1 •
      printedOddMuUncrossedWord31 P
        (x.1 ++ (printedOddHalfSymbolOutput31 out shift x.2.1)::x.2.2))).sum

def printedOddHalfInnerRowsAt31 (out : List P.S → P.S) (shift : List P.S → ℤ)
    (F : List P.S → MvPolynomial ℕ k) (w : List (P.S × ℤ)) (y : P.S × ℤ) : k :=
  ((allCuts w).map fun s =>
    match s.2.1 with
    | [a,b] => ∑ z ∈ (mu₁ P [a,b]).support,
        koszulSign k (cross true P.g w + origin P.g s.1) *
          (printedOddMuUncrossed31 P a b) z *
          printedOddHalfUnsigned31 out shift F ((s.1 ++ z::s.2.2).map Prod.fst) (charge true w)
            (printedOddHalfWordArgs31 s.1 ++
              (((a.2:k)/2 + (b.2:k)/2) :: printedOddHalfWordArgs31 s.2.2)) y
    | _ => 0).sum

theorem printedOddHalfSymbolNativeDeltaAt31
    (out : List P.S → P.S) (shift : List P.S → ℤ)
    (F : List P.S → MvPolynomial ℕ k) (p : ℤ)
    (hF : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p
      (printedOddHalfSingleSymbol31 P.g out shift F))
    (w : List (P.S × ℤ)) (y : P.S × ℤ) :
    δ (dg₁ P) p (printedOddHalfSingleSymbol31 P.g out shift F) w y =
      printedOddHalfOuterRows31 P out shift F p w y -
        koszulSign k p * printedOddHalfInnerRowsAt31 P out shift F w y := by
  let f := printedOddHalfSingleSymbol31 P.g out shift F
  have hO : brace (wt true P.g) (mu₁ P) [(p,f)] w = printedOddHalfOuterRows31 P out shift F p w := by
    simpa only [f,printedOddHalfOuterRows31] using
      printedOddNativeMuOuterHalfAllCuts31 P out shift F p hF w
  have hI : brace (wt true P.g) f [(1,mu₁ P)] w y = printedOddHalfInnerRowsAt31 P out shift F w y := by
    simpa only [f,printedOddHalfInnerRowsAt31] using
      printedOddHalfSymbolNativeMuAllSlots31 P out shift F w y
  change δ (dg₁ P) p f w y = _
  rw [δ_eval,dg₁_m,differential,bracket]
  change (brace (wt true P.g) (mu₁ P) [(p,f)] w -
      koszulSign k (1*p) • brace (wt true P.g) f [(1,mu₁ P)] w) y = _
  rw [one_mul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hO,hI]

#print axioms printedOddHalfSymbolNativeDeltaAt31
end HigherReconstruction.ContactFormal.HKR
