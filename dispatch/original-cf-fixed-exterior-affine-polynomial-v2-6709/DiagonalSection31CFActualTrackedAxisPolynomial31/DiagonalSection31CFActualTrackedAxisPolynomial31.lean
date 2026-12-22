import HigherReconstruction.HHAngularGraphOperator

/-! Algebraic half evaluation of the original affine tracked periods.
The inserted period is the original inner output tag plus the precise
sum of the ORIGINAL block moves. No split is reindexed here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
variable {k I J B : Type} [Field k] [Fintype I] [DecidableEq I]


open scoped BigOperators





open MvPolynomial

theorem printedCFCutEvalSubst31 (f : B → MvPolynomial J k)
    (F : MvPolynomial B k) (u : J → k) :
    MvPolynomial.eval u (MvPolynomial.aeval f F) =
      MvPolynomial.eval (fun p => MvPolynomial.eval u (f p)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p q hp => simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,hp]

def printedCFTrackAxisPolynomial31 (P : Palette k I) (x : Track J (E P)) : MvPolynomial J k :=
  C (x.1.2:k) + MvPolynomial.map (Int.castRingHom k) x.2

theorem printedCFTrackAxisPolynomialAtInt31 (P : Palette k I)
    (x : Track J (E P)) (u : Var J) :
    MvPolynomial.eval (fun p => (u p:k)) (printedCFTrackAxisPolynomial31 P x) =
      ((readG u x).2:k) := by
  have hm : atZ u (MvPolynomial.map (Int.castRingHom k) x.2) =
      (MvPolynomial.eval u x.2:k) := by
    rw [atZ,MvPolynomial.eval_map]
    exact (eval₂_comp_left (Int.castRingHom k) (RingHom.id ℤ) u x.2).symm
  change MvPolynomial.eval (fun p => (u p:k))
    (C (x.1.2:k) + MvPolynomial.map (Int.castRingHom k) x.2) =
      (x.1.2+MvPolynomial.eval u x.2:ℤ)
  rw [map_add,eval_C,Int.cast_add]
  exact congrArg (fun z : k => (x.1.2:k)+z) hm

theorem printedCFTrackInsertedAxisPolynomial31 (P : Palette k I)
    (m : List (Track J (E P))) (y : E P) (u : J → k) :
    MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P (y,tally m)) =
      (y.2:k) + (m.map (fun x => MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom k) x.2))).sum := by
  simp only [printedCFTrackAxisPolynomial31,map_add,eval_C,tally,map_list_sum,List.map_map,
    Function.comp_def]

#print axioms printedCFCutEvalSubst31
#print axioms printedCFTrackAxisPolynomialAtInt31
#print axioms printedCFTrackInsertedAxisPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
