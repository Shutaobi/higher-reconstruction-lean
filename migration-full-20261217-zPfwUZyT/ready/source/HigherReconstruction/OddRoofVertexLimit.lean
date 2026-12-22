import HigherReconstruction.OddRoofVertexSeries
import HigherReconstruction.OddRoofFlowTriangle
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


omit [CharZero k] in
theorem square_sub (B : ℕ → Arrays P)
    (hb : ∀ i : ℕ, B i ∈ tail P .even (W:ℤ) (i:ℤ) 1) (m : ℕ) :
    binary P (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) -
      ∑ i ∈ range m, diag P B i ∈ tail P .even (W:ℤ) (m:ℤ) 2 := by
  simp only [diag,map_sum,LinearMap.sum_apply]
  rw [sum_comm,triangle (fun i j => binary P (B i) (B j)),← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [← Finset.sum_sdiff_eq_sub (range_mono (Nat.sub_le m i))]
  apply Submodule.sum_mem
  intro j hj
  have ej := (mem_sdiff.mp hj).2
  simp only [mem_range] at ej
  rw [binary_apply]
  exact tail_mono P (show (m:ℤ) ≤ i + (j:ℤ) by omega)
    (tail_bracket P (hb i) (hb j))

omit [CharZero k] in
theorem perturb {v z : Arrays P} {r : ℤ} (hv : v ∈ Pos P .even (W:ℤ) 1)
    (hz : z ∈ Pos P .even (W:ℤ) 1) (hd : v-z ∈ tail P .even (W:ℤ) r 1) :
    binary P v v - binary P z z ∈ tail P .even (W:ℤ) r 2 := by
  have eq : binary P v v - binary P z z =
      binary P (v-z) v + binary P z (v-z) := by
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]
  rw [eq,binary_apply,binary_apply]
  apply Submodule.add_mem
  · exact tail_mono P (show r ≤ r+1 by omega) (tail_bracket P hd hv)
  · exact tail_mono P (show r ≤ 1+r by omega) (tail_bracket P hz hd)

theorem off_shell (e : T.Equation o) (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    curvature P .even (T.star x) - ∑ i ∈ range n, markedRow T o x i ∈
    tail P .even (W:ℤ) (↑(n+2:ℕ)) 2 := by
  have hz : block T x (n+2) ∈ Pos P .even (W:ℤ) 1 := by
    rw [block_succ]
    exact partial_mem P (T.point_grows hx).adic (n+1)
  have h := star_sub T hx n
  have hb := perturb (T.star_positive hx) hz h
  have hs := square_sub (divRow T x) (div_mem T hx) (n+2)
  rw [← partial_eq e hx n,curvature,← binary_apply,add_sub_add_comm,
    ← map_sub,← smul_sub]
  apply Submodule.add_mem _ (tail_d P h)
  apply Submodule.smul_mem
  rw [← sub_add_sub_cancel _ (binary P (block T x (n+2)) (block T x (n+2))) _]
  exact Submodule.add_mem _ hb hs

theorem internal_vertex (P : Palette k I) (o : Weight.Labels I) (W : ℕ) :
    DR214Vertex P o W := by
  intro _ _ T g x hx m
  exact ⟨m,fun n hn => tail_mono P
    (show (m:ℤ)+1 ≤ ↑(n+2:ℕ) by omega) (off_shell g.commutes hx n)⟩

#print axioms square_sub
#print axioms perturb
#print axioms off_shell
#print axioms internal_vertex
end Vertex
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
