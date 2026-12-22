import HigherReconstruction.DiagonalSection31CFFirstNativeMuInnerCutRead31
import HigherReconstruction.DiagonalSection31OriginalOneBraceScalarCuts31

/-! The actual native brace coefficient for an inner μ₁, at one output
label. We inject just that scalar column, which is enough for this
coefficient of the inner brace. No unproved cochain or infinite exterior
sum is substituted for the selected first Taylor column. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

theorem printedCFFirstNativeMuInnerAllCuts31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w : List (B.S × ℤ)) (v : B.S) (t : ℤ) :
    let y : B.S × ℤ := (v,2*t+charge true w)
    brace (wt true B.g) (fun u => Finsupp.single y
      (printedCFFirstActualHalfScalar31 B o W d x u y)) [(1,mu₁ B)] w y =
    ((allCuts w).map fun c =>
      match c.2.1 with
      | [a,b] => ∑ z ∈ (mu₁ B [a,b]).support,
          printedCFFirstNativeMuInnerCoeff31 B o W d x w c.1 c.2.2 a b z v t
      | _ => 0).sum := by
  intro y
  rw [originalOneBraceScalarCuts31]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ hc
  match m with
  | [] | [_] | _::_::_::_ => simp [mu₁]
  | [a,b] =>
    simp only [one_mul,Finset.mul_sum,Finsupp.single_eq_same]
    apply Finset.sum_congr rfl
    intro z hz
    simpa only [mul_assoc] using printedCFFirstNativeMuInnerCut_at31 B o W d x v t hc hz

#print axioms printedCFFirstNativeMuInnerAllCuts31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
