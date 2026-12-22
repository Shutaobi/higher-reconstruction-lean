import HigherReconstruction.OddRoofDiscPotential
/-! Exactly the fragment of Smith, arXiv:1910.01096v3, Cor. 3.10
(Defs. 1.10, 1.12, Rem. 1.11/1.13, Ex. 1.14) needed for the alternate
marked descent. Both structures are fixed in the identical palette.
The right-insertion convention is made explicit. Neither an arbitrary
quasi-isomorphism nor unmarked minimal uniqueness supplies this input. -/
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


structure Marked (m n : Co k P.S) where
  arrow : Palette.Local P P (Smith.adjust P.g m) (Smith.adjust P.g n)
  strict : HigherReconstruction.HHBarMap.Strict P.u P.u arrow.f
  leading : ∀ a b, P.g a ≤ P.g b → arrow.f [a] b = Finsupp.single a (1:k) b

/-- External theorem in Phase 1. Only the leading condition on arity
one is retained, together with strict units, parity and the raw Eq. (4).
There is no conclusion about a marked gauge or an unfolded model. -/
def Corollary310 : Prop :=
  ∀ (m n : Co k P.S) (h : MvPowerSeries I k),
    h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 →
    m [] = 0 → n [] = 0 →
    P.Super (Smith.adjust P.g m) → P.Super (Smith.adjust P.g n) →
    P.Potential (Smith.adjust P.g m) h → P.Potential (Smith.adjust P.g n) h →
    Nonempty (Marked P m n)

theorem grade (s : P.Super (Smith.adjust P.g m)) : Parity P.g P.g 1 m := by
  simpa only [Smith.invol] using Smith.adjusted s.grade

variable (c : Marked P m n)

omit [CharZero k] in
theorem finite_chain :
    (expand c.arrow.f).comp (insertionBar P.g m) =
    (insertionBar P.g n).comp (expand c.arrow.f) :=
  (Smith.eq4 c.arrow.parity).mp c.arrow.morphism

theorem unfold_chain (s : P.Super (Smith.adjust P.g m)) (t : P.Super (Smith.adjust P.g n))
    (d : Bool) :
    (expand (lift d P.g P.g 0 c.arrow.f)).comp
        (insertionBar (wt d P.g) (lift d P.g P.g 1 m)) =
      (insertionBar (wt d P.g) (lift d P.g P.g 1 n)).comp
        (expand (lift d P.g P.g 0 c.arrow.f)) :=
  c.arrow.parity.chain (grade P s) (grade P t) d (finite_chain P c)

theorem even_input (s : P.Super (Smith.adjust P.g m)) (t : P.Super (Smith.adjust P.g n)) :
    Unary.Taylor.Input P.evenFrame P.evenFrame (lift false P.g P.g 0 c.arrow.f)
      (lift false P.g P.g 1 m) (lift false P.g P.g 1 n) :=
  ⟨P.to_even ((P.right_minimal _).mp s.minimal),P.to_even ((P.right_minimal _).mp t.minimal),
   c.arrow.parity.bij false c.arrow.bij,c.arrow.parity.grade false,unfold_chain P c s t false⟩

theorem lift_unit (d : Bool) :
    HigherReconstruction.HHBarMap.Strict (P.u,0) (P.u,0) (lift d P.g P.g 0 c.arrow.f) :=
  extend_strict P.unit_grade P.unit_grade c.strict d

omit [CharZero k] in
theorem axis_single (a : P.S) (ha : P.g a ≤ 0) :
    c.arrow.f [a] = Finsupp.single a (1:k) := by
  ext b
  by_cases e : P.g a ≤ P.g b
  · exact c.leading a b e
  have ne : b ≠ a := fun h => e (by rw [h])
  rw [Finsupp.single_eq_of_ne ne]
  by_contra h
  have q := c.arrow.parity [a] b (Finsupp.mem_support_iff.mpr h)
  have c₀ : -1 ≤ P.g b := by rw [Palette.g]; omega
  simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.ModEq] at q
  omega

omit [CharZero k] in
theorem lift_single {a : P.S} (e : c.arrow.f [a] = Finsupp.single a (1:k)) (d : Bool) (j : ℤ) :
    lift d P.g P.g 0 c.arrow.f [(a,j)] = Finsupp.single (a,j) 1 := by
  rw [lift,cross_one,sign_zero,one_smul,List.map_cons,List.map_nil,e,move_single]
  have f : (degree (wt d P.g) [(a,j)] + 0 - P.g a) / step d = j := by
    cases d <;> simp only [degree,wt,step,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;>
      omega
  rw [f]

#print axioms finite_chain
#print axioms unfold_chain
#print axioms even_input
#print axioms lift_unit
#print axioms axis_single
#print axioms lift_single
end SmithMark
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
