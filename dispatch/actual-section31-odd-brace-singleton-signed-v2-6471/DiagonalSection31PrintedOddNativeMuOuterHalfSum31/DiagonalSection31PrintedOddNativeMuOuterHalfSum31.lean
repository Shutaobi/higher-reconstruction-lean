import HigherReconstruction.DiagonalSection31PrintedOddMuOuterWordRead31
import HigherReconstruction.DiagonalSection31PrintedOddSlotSign31

/-! The complementary original brace, with the original Clifford
multiplication on the outside and one given homogeneous half-power
symbol inside. The proof takes the native allCuts list, keeps empty
middle pieces when allowed, and reads the one actual finite column
before applying the signed-position identity. No higher Taylor
equations or identification with a chosen formality map are claimed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedOddNativeMuOuterHalfAllCuts31
    (out : List P.S → P.S) (shift : List P.S → ℤ)
    (F : List P.S → MvPolynomial ℕ k) (p : ℤ)
    (hF : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p
      (printedOddHalfSingleSymbol31 P.g out shift F)) (w : List (P.S × ℤ)) :
    brace (wt true P.g) (mu₁ P) [(p,printedOddHalfSingleSymbol31 P.g out shift F)] w =
      ((allCuts w).map fun x => koszulSign k (cross true P.g w + p*origin P.g x.1) •
        (printedOddHalfSymbolScalar31 F x.2.1 •
          printedOddMuUncrossedWord31 P
            (x.1 ++ (printedOddHalfSymbolOutput31 out shift x.2.1)::x.2.2))).sum := by
  simp only [brace,aux,zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,b,r⟩ hc
  let z := printedOddHalfSymbolOutput31 out shift b
  let t := printedOddHalfSymbolScalar31 F b
  rw [printedOddHalfSingleSymbol_raw31]
  change koszulSign k (p*degree (wt true P.g) l) •
      Finsupp.linearCombination k (fun a => mu₁ P (l ++ a::r))
        (Finsupp.single z (koszulSign k (cross true P.g b)*t)) =
    koszulSign k (cross true P.g w + p*origin P.g l) •
      (t • printedOddMuUncrossedWord31 P (l ++ z::r))
  rw [Finsupp.linearCombination_single]
  by_cases ht : t=0
  · simp only [ht,mul_zero,zero_smul,smul_zero]
  · have hz := printedOddHalfSymbolOutput_mem31 P.g out shift F b ht
    have hp : wt true P.g z = degree (wt true P.g) b+p := hF b z hz
    have hq : z.2 = charge true b+2*shift (b.map Prod.fst) := rfl
    have hs := printedOddSlotSign31 (k:=k) P.g l b r z p (shift (b.map Prod.fst)) hp hq
    rw [cuts_eq hc] at hs
    rw [printedOddMuWordRead31 P (l ++ z::r)]
    calc
      _ = koszulSign k (cross true P.g b +
            (cross true P.g (l ++ ([z] ++ r)) + p*degree (wt true P.g) l)) •
            (t • printedOddMuUncrossedWord31 P (l ++ z::r)) := by
          simp only [List.cons_append,List.nil_append,smul_smul,
            HigherReconstruction.BarMarked.koszulSign_add]
          apply congrArg (fun q : k => q • printedOddMuUncrossedWord31 P (l ++ z::r))
          ring
      _ = _ := by rw [hs]

#print axioms printedOddNativeMuOuterHalfAllCuts31
end HigherReconstruction.ContactFormal.HKR
