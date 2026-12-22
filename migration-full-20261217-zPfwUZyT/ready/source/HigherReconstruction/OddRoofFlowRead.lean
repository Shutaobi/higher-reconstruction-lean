import HigherReconstruction.OddRoofFlowPush
/-! Exact finite output reads. A negative weight forces the zero
coefficient, not an extraneous nullary Taylor term. -/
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


omit [CharZero k] in
theorem coefficient_zero {p s : ℤ} {f : Arrays P}
    (h : f ∈ tail P .even (W:ℤ) s p) (w : List (E P)) (j : E P)
    (e : weight P (W:ℤ) false w j < s) : f w j = 0 := by
  by_contra b
  exact (not_le.mpr e) (((tail_iff P).mp h).2 w j (Finsupp.mem_support_iff.mpr b))

theorem Growing.read {f : ℕ → Arrays P} {p : ℤ} (h : Growing P W p f)
    (w : List (E P)) (j : E P) {m : ℕ} (hm : weight P (W:ℤ) false w j ≤ (m:ℤ)) :
    total P W p f w j = ∑ i ∈ range m, f i w j := by
  have e := coefficient_zero (h.cut m) w j (by omega)
  rwa [Pi.sub_apply,Finsupp.sub_apply,sub_eq_zero,sum_apply,Finsupp.finset_sum_apply] at e

theorem Growing.word {f : ℕ → Arrays P} {p : ℤ} (h : Growing P W p f)
    (w : List (E P)) {m : ℕ} (hm : cutoff I (W:ℤ) p w.length ≤ m) :
    total P W p f w = ∑ i ∈ range m, f i w := by
  have e := word_vanish P (h.cut m) w hm
  rwa [Pi.sub_apply,sub_eq_zero,sum_apply] at e

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


theorem star_read (hx : x ∈ Weight.Pos k I W 1) (w : List (E P)) (j : E P) :
    T.star x w j = ∑ n ∈ range (weight P (W:ℤ) false w j).toNat,
      T.pointRow x n w j :=
  (T.point_grows hx).read w j (by omega)

theorem star_word (hx : x ∈ Weight.Pos k I W 1) (w : List (E P))
    {m : ℕ} (hm : cutoff I (W:ℤ) 1 w.length ≤ m) :
    T.star x w = ∑ n ∈ range m, T.pointRow x n w :=
  (T.point_grows hx).word w hm

theorem star_iff (hx : x ∈ Weight.Pos k I W 1) (f : Arrays P) :
    T.star x = f ↔ ∀ (w : List (E P)) (j : E P),
      (∑ n ∈ range (weight P (W:ℤ) false w j).toNat,
        T.pointRow x n w j) = f w j := by
  simp only [← T.star_read hx]
  exact ⟨fun e w j => by rw [e],fun e => funext fun w => Finsupp.ext (e w)⟩

#print axioms coefficient_zero
#print axioms Growing.read
#print axioms Growing.word
#print axioms star_read
#print axioms star_word
#print axioms star_iff
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
