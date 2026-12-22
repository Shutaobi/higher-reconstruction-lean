import HigherReconstruction.DiagonalSection31OriginalOneBraceScalarCuts31
import HigherReconstruction.OddRoofLinear
import HigherReconstruction.OddRoofDG

/-! Coefficient locality for the two terms of the actual odd Hochschild
differential. At a fixed native output (v,q) the inner μ₁ term reads only
that coefficient of the outside cochain at the actual collapsed words.
The outer μ₁ term still keeps its own genuine support sum. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped BigOperators
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedCFFirstNativeInnerTargetProj31 (f : Co k (P.S × ℤ))
    (w : List (P.S × ℤ)) (v : P.S) (q : ℤ) :
    brace (wt true P.g) f [(1,mu₁ P)] w (v,q) =
      brace (wt true P.g) (fun u => Finsupp.single (v,q) (f u (v,q)))
        [(1,mu₁ P)] w (v,q) := by
  rw [originalOneBraceScalarCuts31 (wt true P.g) 1 f (mu₁ P) w (v,q),
    originalOneBraceScalarCuts31 (wt true P.g) 1
      (fun u => Finsupp.single (v,q) (f u (v,q))) (mu₁ P) w (v,q)]
  simp only [Finsupp.single_eq_same]

theorem printedCFFirstNativeDeltaTargetCuts31 (p : ℤ) (f : Co k (P.S × ℤ))
    (w : List (P.S × ℤ)) (v : P.S) (q : ℤ) :
    δ (dg₁ P) p f w (v,q) =
      ((allCuts w).map fun c =>
        koszulSign k (p*degree (wt true P.g) c.1) *
          (∑ z ∈ (f c.2.1).support, (f c.2.1) z *
            (mu₁ P (c.1 ++ z::c.2.2)) (v,q))).sum -
      koszulSign k p * (brace (wt true P.g)
        (fun u => Finsupp.single (v,q) (f u (v,q))) [(1,mu₁ P)] w) (v,q) := by
  rw [δ_eval,dg₁_m,
    _root_.HigherReconstruction.OddRoof.Taylor.differential,
    _root_.HigherReconstruction.OddRoof.Taylor.bracket]
  change (brace (wt true P.g) (mu₁ P) [(p,f)] w -
      koszulSign k (1*p) • brace (wt true P.g) f [(1,mu₁ P)] w) (v,q) = _
  rw [one_mul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
    originalOneBraceScalarCuts31 (wt true P.g) p (mu₁ P) f w (v,q),
    printedCFFirstNativeInnerTargetProj31 P f w v q]

#print axioms printedCFFirstNativeInnerTargetProj31
#print axioms printedCFFirstNativeDeltaTargetCuts31
end HigherReconstruction.ContactFormal.HKR.CF
