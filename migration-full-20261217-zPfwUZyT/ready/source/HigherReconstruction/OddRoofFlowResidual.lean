import HigherReconstruction.OddRoofFlowPush
/-! Off-shell curvature of a completed one-form. We put dt on the
left, as in Dolgushev–Rogers (2.20), (2.21). In a Taylor term of
the twisted linear map there are two ways to produce dt: the error
itself contains dt, or one of the other arguments supplies it. -/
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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


def residual (o : Weight.Labels I) (a : ℕ → LP k I) (t : ℕ) : LP k I :=
  (2:k)⁻¹ • ∑ u ∈ antidiagonal t, Weight.br o 1 1 (a u.2) (a u.1)

def velocity (o : Weight.Labels I) (a b : ℕ → LP k I) (t : ℕ) : LP k I :=
  ((t+1:ℕ):k) • a (t+1) - ∑ u ∈ antidiagonal t, Weight.br o 1 0 (a u.2) (b u.1)

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


def marked (p : ℤ) (a c : ℕ → LP k I) (t n : ℕ) : Arrays P :=
  (Nat.factorial n : k)⁻¹ •
    ∑ i ∈ range (t+1), T.expand a n [(p,c i)] (t-i)

def mixed (a b c : ℕ → LP k I) (t n : ℕ) : Arrays P :=
  (Nat.factorial n : k)⁻¹ •
    ∑ i ∈ range (t+1), ∑ j ∈ range (t-i+1),
      T.expand a n [(0,b i),(2,c j)] (t-i-j)

theorem slot_zero (u v : Word k I) (p : ℤ) : T.U (u++(p,0)::v) = 0 := by
  obtain ⟨f,hf⟩ := T.slot u v p
  rw [← hf _ (Submodule.zero_mem _),map_zero]

theorem expand_zero (u v : Word k I) (p : ℤ) (a : ℕ → LP k I) (n t : ℕ) :
    T.expand a n (u++(p,0)::v) t = 0 := by
  induction n generalizing v t with
  | zero => simp [expand,slot_zero]
  | succ n ih =>
    rw [expand]
    apply sum_eq_zero
    intro i _
    rw [List.append_assoc,List.cons_append,ih]

theorem marked_zero (p : ℤ) (a : ℕ → LP k I) (t n : ℕ) : T.marked p a 0 t n = 0 := by
  rw [marked]
  refine (congrArg (fun w : Arrays P => ((Nat.factorial n:k)⁻¹) • w) (a₂:=0) ?_).trans (smul_zero _)
  apply sum_eq_zero
  intro i _
  exact T.expand_zero [] [] p a n (t-i)

theorem mixed_zero (a b : ℕ → LP k I) (t n : ℕ) : T.mixed a b 0 t n = 0 := by
  rw [mixed]
  refine (congrArg (fun w : Arrays P => ((Nat.factorial n:k)⁻¹) • w) (a₂:=0) ?_).trans (smul_zero _)
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  exact T.expand_zero [(0,b i)] [] 2 a n (t-i-j)

#print axioms slot_zero
#print axioms expand_zero
#print axioms marked_zero
#print axioms mixed_zero
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
