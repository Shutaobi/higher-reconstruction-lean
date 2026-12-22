import HigherReconstruction.OddRoofVertexCount
/-! The shifted relation after counting subsets of every cardinality.
There is one binary source error for each unordered pair of inputs. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

namespace Vertex
variable {n i j : ℕ} {x : LP k I} {T : Series P W}


omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem complement (s : Finset (Fin n)) : sᶜ.card = n-s.card := by
  rw [Finset.card_compl,Fintype.card_fin]

omit [CharZero k] in
theorem choose_pair (n : ℕ) (v : Arrays P) :
    (∑ s : Finset (Fin n), if s.card=2 then v else 0) = n.choose 2 • v := by
  rw [count n (fun i => if i=2 then v else 0)]
  by_cases e : 2 ≤ n
  · rw [sum_eq_single_of_mem 2 (mem_range.mpr (by omega))]
    · simp
    intro i _ hi
    simp [hi]
  rw [Nat.choose_eq_zero_of_lt (by omega),zero_smul]
  apply sum_eq_zero
  intro i hi
  simp [show i ≠ 2 from by have := mem_range.mp hi;omega]

omit [CharZero k] in
theorem binom (n : ℕ) (F : ℕ → Arrays P) :
    (∑ s : Finset (Fin n), F s.card) =
      ∑ i ∈ range (n+1), (n.choose i:k) • F i := by
  rw [count]
  simp only [Nat.cast_smul_eq_nsmul]

theorem ordered (e : T.Equation o) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    dAt P .even 1 (plain T x n) + (2:k)⁻¹ •
      (∑ i ∈ range (n+1), (n.choose i:k) •
        br P .even 1 1 (plain T x i) (plain T x (n-i))) =
      (n.choose 2:k) • withPair T o x (n-2) := by
  have h := e (fun _ : Fin n => (1,x)) n
    (by rw [List.ofFn_const]; exact Bound.repeat hx n)
  simp only [List.ofFn_const,ones,equal_sign,one_smul,selected,complement,
    bracket_term,pair_term] at h
  rw [binom n (fun i => br P .even 1 1 (plain T x i) (plain T x (n-i))),choose_pair] at h
  rw [Nat.cast_smul_eq_nsmul]
  exact h

#print axioms complement
#print axioms choose_pair
#print axioms binom
#print axioms ordered
end Vertex
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
