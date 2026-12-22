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
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem FixedCompletedTaylorData31.repeatedEquation31
    (T : FixedCompletedTaylorData31 P o W) {x : HigherReconstruction.ContactFormal.Series.Poly k I}
    (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    dAt P .fixed 1 (T.repeatedValue31 x n) +
      (2:k)⁻¹ • (∑ i ∈ range (n+1), (n.choose i:k) •
        br P .fixed 1 1 (T.repeatedValue31 x i) (T.repeatedValue31 x (n-i))) =
      (n.choose 2:k) • T.repeatedPairValue31 x (n-2) := by
  have e := T.commutes (fun _ : Fin n => (1,x)) (n:ℤ)
    (by rw [List.ofFn_const]; exact Bound.repeat hx n)
  have sz : Weight.χ k ((1:ℤ)-1) = 1 := by
    simp only [sub_self,Weight.χ,Int.zero_emod,if_true]
  simp only [List.ofFn_const,Vertex.ones,Vertex.equal_sign,Vertex.selected,
    Vertex.complement,sz,one_smul] at e
  have read (s : Finset (Fin n)) :
      (match List.replicate s.card ((1:ℤ),x) with
      | [i,j] => T.U (combine o i j :: List.replicate (n-s.card) (1,x))
      | _ => 0) =
      if s.card = 2 then T.repeatedPairValue31 x (n-2) else 0 :=
    T.repeatedIncoming31 x s.card n
  have sums : (∑ s : Finset (Fin n),
      (match List.replicate s.card ((1:ℤ),x) with
      | [i,j] => T.U (combine o i j :: List.replicate (n-s.card) (1,x))
      | _ => 0)) =
      (∑ s : Finset (Fin n), if s.card = 2 then T.repeatedPairValue31 x (n-2) else 0) :=
    sum_congr rfl (fun i _ => read i)
  have b := Vertex.binom n (fun i => br P .fixed 1 1
    (T.U (List.replicate i (1,x))) (T.U (List.replicate (n-i) (1,x))))
  have left := congrArg
    (fun u : Arrays P => dAt P .fixed 1 (T.U (List.replicate n (1,x))) + (2:k)⁻¹ • u) b
  have right := Vertex.choose_pair n (T.repeatedPairValue31 x (n-2))
  rw [Nat.cast_smul_eq_nsmul]
  exact left.symm.trans (e.trans (sums.trans right))

#print axioms FixedCompletedTaylorData31.repeatedEquation31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
