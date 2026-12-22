import HigherReconstruction.DiagonalSection31PrintedOddHalfSingleSymbol31
import HigherReconstruction.DiagonalSection31PrintedOddActualMuHalfSlot31

/-! Normalize both the scalar phase and the half-exponent argument list
at one actual product column. The phase is a direct specialization of
the exact supported-column polynomial identity, not a new sign rule. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedOddMuCutScalarPhase31 {w l r : List (P.S × ℤ)} {a b z : P.S × ℤ}
    (hc : (l,[a,b],r) ∈ allCuts w) (hz : z ∈ (mu₁ P [a,b]).support) :
    koszulSign k (degree (wt true P.g) l) * (mu₁ P [a,b]) z *
        koszulSign k (cross true P.g (l ++ z::r)) =
      koszulSign k (cross true P.g w + origin P.g l) * (printedOddMuUncrossed31 P a b) z := by
  have h := printedOddNativeMuHalfSlot31 P l r a b z hz
    (MvPolynomial.C (1:k) : MvPolynomial (Option Unit) k) (fun _ => 0)
  simp only [printedOddHalfSlotValue31,MvPolynomial.eval_C,mul_one] at h
  rw [cuts_eq hc] at h
  calc
    _ = koszulSign k (cross true P.g (l ++ ([z] ++ r)) + degree (wt true P.g) l) *
          (mu₁ P [a,b]) z := by
      simp only [List.cons_append,List.nil_append,HigherReconstruction.BarMarked.koszulSign_add]
      ring
    _ = _ := h

theorem printedOddMuCutHalfArgs31 (l r : List (P.S × ℤ)) (a b z : P.S × ℤ)
    (hz : z ∈ (mu₁ P [a,b]).support) :
    printedOddHalfWordArgs31 (k:=k) (l ++ z::r) =
      printedOddHalfWordArgs31 l ++
        (((a.2:k)/2+(b.2:k)/2) :: printedOddHalfWordArgs31 r) := by
  have h : z ∈ (P.odd.repr (P.odd a * P.odd b)).support := by
    change z ∈ (koszulSign k (wt true P.g a) • P.odd.repr (P.odd a * P.odd b)).support at hz
    exact Finsupp.support_smul hz
  simp only [printedOddHalfWordArgs31,List.map_append,List.map_cons,
    printedOddProductExponent31 P a b z h,Int.cast_add,add_div]

#print axioms printedOddMuCutScalarPhase31
#print axioms printedOddMuCutHalfArgs31
end HigherReconstruction.ContactFormal.HKR
