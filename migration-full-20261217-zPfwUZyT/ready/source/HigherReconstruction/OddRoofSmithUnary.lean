import HigherReconstruction.OddRoofSmithMark
/-! An identity on the associated graded only gives the leading term.
Here parity/filtration at degree one, followed by multiplicativity on
actual exterior generators, removes every lower unary correction. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace SmithMark
variable [CharZero k]
variable (P : Palette k I) {m n : Co k P.S}


variable (c : Marked P m n)
variable (s : P.Super (Smith.adjust P.g m)) (t : P.Super (Smith.adjust P.g n))

theorem basis_fixed (z : E P) (hz : P.g z.1 ≤ 0) :
    (even_input P c s t).f₁.e (P.basic z) = P.basic z := by
  change (even_input P c s t).f₁.e (P.evenFrame.basis z) = P.evenFrame.basis z
  rw [(even_input P c s t).basis,lift_single P c (axis_single P c z.1 hz) false z.2,
    P.evenFrame.decode_single]

theorem theta_fixed (i : I) :
    (even_input P c s t).f₁.e (theta k i) = theta k i := by
  rw [← P.basic.linearCombination_repr (theta k i),Finsupp.linearCombination_apply,map_finsuppSum]
  refine Finsupp.sum_congr ?_
  intro z hz
  have e : P.g z.1 ≤ 0 := by rw [Palette.g,P.axis_order i z hz];simp
  rw [map_smul,basis_fixed P c s t z e]

theorem wedge_fixed (w : List I) :
    (even_input P c s t).f₁.e (wedge k w) = wedge k w := by
  induction w with
  | nil => exact map_one (even_input P c s t).f₁.ring
  | cons i w ih =>
    rw [wedge_cons,(even_input P c s t).f₁.mul,theta_fixed P c s t,ih]

include s t in
theorem unary_identity (a : P.S) : c.arrow.f [a] = Finsupp.single a (1:k) := by
  have fixed : (even_input P c s t).f₁.e (P.evenFrame.basis (a,0)) =
      P.evenFrame.basis (a,0) := by
    have eq : P.evenFrame.basis (a,0) = wedge k (P.repr a) := by
      change P.basic (a,0) = _
      rw [P.basic_eq,P.word_eq]
      change (1:FormalDiagonalHessian.Periodic k) • a.val = _
      exact one_smul _ _
    rw [eq,wedge_fixed P c s t]
  have e : lift false P.g P.g 0 c.arrow.f [(a,0)] = Finsupp.single (a,0) 1 := by
    apply P.evenFrame.decode.injective
    rw [← (even_input P c s t).basis,P.evenFrame.decode_single,fixed]
  have f := congrArg forget e
  rw [forget_lift,cross_one,sign_zero,one_smul,forget_single] at f
  exact f

include s t in
theorem unfolded_identity (d : Bool) (a : E P) :
    lift d P.g P.g 0 c.arrow.f [a] = Finsupp.single a 1 :=
  lift_single P c (unary_identity P c s t a.1) d a.2

include s t in
theorem unfolded_tangent (d : Bool) :
    AnyOrbit.Tangent P (lift d P.g P.g 0 c.arrow.f) := by
  intro a b e
  rw [unfolded_identity P c s t d a,sub_self] at e
  exact (e rfl).elim

#print axioms basis_fixed
#print axioms theta_fixed
#print axioms wedge_fixed
#print axioms unary_identity
#print axioms unfolded_identity
#print axioms unfolded_tangent
end SmithMark
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
