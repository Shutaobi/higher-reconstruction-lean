import HigherReconstruction.HHBarCharFiberCycle
import HigherReconstruction.HHBarCharPrismPolynomial

/-!
The scalar formula now compares two ordinary evaluation maps on
ordinary Hochschild cohomology, via actual specialized cocycles.
Polynomial dependence was required only separately on each word.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}

variable {W : Odd D} (z : Relative W p) (E : StrictUnit D)


theorem fiber_output (i : Bool) (t : k) :
    D.bar.chi p (D.bar.cls p (fiber z i t)) = Polynomial.value t (polynomial z i) := by
  obtain ⟨M,hM⟩ := output_finite z i
  obtain ⟨N,hN⟩ := eventually_value z i t 1
  let m := max M N
  have e : D.bar.empty p (fiber z i t) = D.bar.empty p (partialValue z i t m) :=
    Subtype.ext (hN m (le_max_right _ _)).symm
  rw [AlgebraBar.chi_mk,e,← AlgebraBar.chi_mk,
    Polynomial.value_range _ _ m (fun n hn => hM n (le_trans (le_max_left _ _) hn)),
    partialValue,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [map_smul,map_smul,polynomial_apply,output]

def Constant (a : D.bar.cycles p) : Prop :=
  ∀ r, z.restriction false r = if r = 0 then a else 0

theorem Constant.extends_class {z : Relative W p} {a : D.bar.cycles p} (h : Constant z a) :
    Extends z (D.bar.cls p a) := by
  intro r
  rw [h r]
  split
  · rfl
  · exact map_zero _

theorem Constant.fixed {z : Relative W p} {a : D.bar.cycles p}
    (h : Constant z a) (t : k) : fiber z false t = a := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨N,hN⟩ := eventually_value z false t v
  have e : partialValue z false t (N+1) = a := by
    rw [partialValue,Finset.sum_eq_single 0]
    · rw [h 0,if_pos rfl,pow_zero,one_smul]
    · intro r _ hr
      rw [h r,if_neg hr,smul_zero]
    · simp
  exact (hN _ (Nat.le_succ N)).symm.trans (congrArg (fun a : D.bar.cycles p => a.val v) e)

variable [CharZero k] {x : D.bar.HH p} {m : ℕ}

include E in
theorem fiber_exp (ext : Extends z x) (h : D.bar.Expires m W.cycle) (t : k) :
    D.bar.chi p (D.bar.cls p (fiber z true t)) =
      D.bar.chi p (D.bar.expAt m W.cycle x t) := by
  rw [fiber_output,scalar_exp z E ext h]

include E in
theorem change_point {a : D.bar.cycles p} (ext : Constant z a)
    (h : D.bar.Expires m W.cycle) (t : k) :
    D.bar.chi p (D.bar.cls p (fiber z true t)) =
      D.bar.chi p (D.bar.expAt m W.cycle (D.bar.cls p (fiber z false t)) t) := by
  rw [ext.fixed]
  exact fiber_exp z E ext.extends_class h t

#print axioms fiber_output
#print axioms Constant.fixed
#print axioms fiber_exp
#print axioms change_point
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
