import HigherReconstruction.DiagonalSection31CFActualFixedCompletedTaylorData31
import HigherReconstruction.OddRoofVertexCount

/-! Two local reads of the actual fixed Taylor equation on repeated
degree-one inputs. The suspended input degrees are zero; no symmetry
or vanishing of a complete Taylor series is assumed here. -/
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

variable (T : FixedCompletedTaylorData31 P o W) (x : HigherReconstruction.ContactFormal.Series.Poly k I)

def FixedCompletedTaylorData31.repeatedValue31 (n : ℕ) : Arrays P :=
  T.U (List.replicate n (1,x))

def FixedCompletedTaylorData31.repeatedPairValue31 (n : ℕ) : Arrays P :=
  T.U ((2,Weight.br o 1 1 x x)::List.replicate n (1,x))

theorem FixedCompletedTaylorData31.repeatedIncoming31 (i n : ℕ) :
    (match List.replicate i ((1:ℤ),x) with
    | [a,b] => T.U (combine o a b :: List.replicate (n-i) (1,x))
    | _ => 0) =
    if i = 2 then T.repeatedPairValue31 x (n-2) else 0 := by
  match i with
  | 0 | 1 | _+3 => rfl
  | 2 =>
    have same : combine o (1,x) (1,x) = (2,Weight.br o 1 1 x x) := by
      simp [combine,shift,Weight.χ]
    change T.U (combine o (1,x) (1,x)::List.replicate (n-2) (1,x)) = _
    rw [same,if_pos rfl]
    rfl

theorem FixedCompletedTaylorData31.repeatedOutgoing31 (i j : ℕ) :
    Weight.χ k (out (List.replicate i ((1:ℤ),x)) - 1) • br P .fixed
      (out (List.replicate i ((1:ℤ),x))) (out (List.replicate j ((1:ℤ),x)))
      (T.U (List.replicate i (1,x))) (T.U (List.replicate j (1,x))) =
      br P .fixed 1 1 (T.repeatedValue31 x i) (T.repeatedValue31 x j) := by
  change Weight.χ k (out (List.replicate i ((1:ℤ),x)) - 1) •
    br P .fixed (out (List.replicate i (1,x))) (out (List.replicate j (1,x)))
      (T.repeatedValue31 x i) (T.repeatedValue31 x j) = _
  rw [Vertex.ones,Vertex.ones,sub_self]
  simp only [Weight.χ,Int.zero_emod,if_true,one_smul]

#print axioms FixedCompletedTaylorData31.repeatedIncoming31
#print axioms FixedCompletedTaylorData31.repeatedOutgoing31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
