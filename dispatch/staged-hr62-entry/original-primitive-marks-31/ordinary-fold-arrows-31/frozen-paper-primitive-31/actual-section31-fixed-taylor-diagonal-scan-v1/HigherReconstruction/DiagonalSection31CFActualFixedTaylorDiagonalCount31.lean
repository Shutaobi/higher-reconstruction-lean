import HigherReconstruction.DiagonalSection31CFActualFixedTaylorDiagonalFaces31
import HigherReconstruction.OddRoofVertexRows

/-! The complete subset scan of the same actual fixed Taylor rule on
the diagonal. This identifies its binomial counts, not those of an
independently supplied even comparison. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem FixedCompletedTaylorData31.repeatedEquation31
    (T : FixedCompletedTaylorData31 P o W) {x : Poly k I}
    (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    dAt P .fixed 1 (T.repeatedValue31 x n) +
      (2:k)⁻¹ • (∑ i ∈ range (n+1), (n.choose i:k) •
        br P .fixed 1 1 (T.repeatedValue31 x i) (T.repeatedValue31 x (n-i))) =
      (n.choose 2:k) • T.repeatedPairValue31 x (n-2) := by
  have e := T.commutes (fun _ : Fin n => (1,x)) (n:ℤ)
    (by rw [List.ofFn_const]; exact Bound.repeat hx n)
  simp only [List.ofFn_const,Vertex.ones,Vertex.equal_sign,one_smul,Vertex.selected,
    Vertex.complement,T.repeatedOutgoing31,T.repeatedIncoming31] at e
  rw [Vertex.binom n (fun i => br P .fixed 1 1
      (T.repeatedValue31 x i) (T.repeatedValue31 x (n-i))),Vertex.choose_pair] at e
  rw [Nat.cast_smul_eq_nsmul]
  exact e

#print axioms FixedCompletedTaylorData31.repeatedEquation31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
