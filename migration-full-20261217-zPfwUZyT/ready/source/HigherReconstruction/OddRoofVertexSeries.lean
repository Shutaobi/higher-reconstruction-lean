import HigherReconstruction.OddRoofVertexDivide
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


def diag (P : Palette k I) (B : ℕ → Arrays P) (n : ℕ) :=
  ∑ i ∈ range (n+1), binary P (B i) (B (n-i))

def block (T : Series P W) (x : LP k I) (n : ℕ) :=
  ∑ i ∈ range n, divRow T x i

theorem divided (e : T.Equation o) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    dAt P .even 1 (divRow T x n) + (2:k)⁻¹ • diag P (divRow T x) n =
    if 2 ≤ n then markedRow T o x (n-2) else 0 := by
  rw [← weighted_source T o hx n,← ordered e hx n,smul_add,
    smul_comm ((n.factorial:k)⁻¹) ((2:k)⁻¹)]
  congr 1
  · rw [divRow,map_smul]
  · apply congrArg ((2:k)⁻¹ • ·)
    rw [diag,smul_sum]
    apply sum_congr rfl
    intro i hi
    exact (weighted_pair T x (Nat.le_of_lt_succ (mem_range.mp hi))).symm

theorem partial_eq (e : T.Equation o) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    dAt P .even 1 (block T x (n+2)) +
      (2:k)⁻¹ • ∑ i ∈ range (n+2), diag P (divRow T x) i =
    ∑ i ∈ range n, markedRow T o x i := by
  rw [block,map_sum,smul_sum,← sum_add_distrib]
  simp_rw [divided e hx]
  induction n with
  | zero => simp [sum_range_succ]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,if_pos (by omega),Nat.add_sub_cancel]

omit [CharZero k] in
theorem block_succ (T : Series P W) (x : LP k I) (n : ℕ) :
    block T x (n+1) = ∑ i ∈ range n, T.pointRow x i := by
  rw [block,sum_range_succ']
  have hz : divRow T x 0 = 0 := by simp [divRow,plain,T.zero]
  rw [hz,add_zero]
  rfl

omit [CharZero k] in
theorem div_mem (T : Series P W) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    divRow T x n ∈ tail P .even (W:ℤ) (n:ℤ) 1 := by
  cases n with
  | zero => simp [divRow,plain,T.zero]
  | succ n =>
    rw [Nat.cast_succ]
    exact T.point_grows hx n

theorem star_sub (T : Series P W) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    T.star x - block T x (n+2) ∈ tail P .even (W:ℤ) (↑(n+2:ℕ)) 1 := by
  rw [block_succ,Nat.cast_succ]
  exact T.star_cut hx (n+1)

#print axioms divided
#print axioms partial_eq
#print axioms block_succ
#print axioms div_mem
#print axioms star_sub
end Vertex
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
