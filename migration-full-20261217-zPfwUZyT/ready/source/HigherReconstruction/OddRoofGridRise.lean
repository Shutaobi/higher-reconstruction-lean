import HigherReconstruction.OddRoofGridTest
/-! Translate the Laurent powers without changing the exterior
or derivative labels. This identifies the two exact pair lanes,
including negative input weights. -/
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

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

def rise (i : Key I) (a : ℤ) : Key I := ⟨i.s,i.r+a,i.e⟩

omit [Fintype I] [DecidableEq I] in
theorem rise_zero (i : Key I) : rise i 0 = i := by simp [rise]

omit [Fintype I] [DecidableEq I] in
theorem rise_add (i : Key I) (a b : ℤ) : rise (rise i a) b = rise i (a+b) := by
  simp [rise,add_assoc]

omit [Fintype I] [DecidableEq I] in
theorem rise_degree (i : Key I) (a : ℤ) : deg (rise i a) = deg i + 2*a := by
  simp only [rise,deg,Weight.deg]
  omega

omit [Fintype I] in
theorem rise_wt (W : ℕ) (i : Key I) (a : ℤ) :
    Weight.wt W (rise i a) = Weight.wt W i - 2*(W:ℤ)*a := by
  simp only [rise,Weight.wt,Weight.weight]
  ring

omit [Fintype I] [DecidableEq I] in
theorem rise_sign (k : Type) [Field k] (i : Key I) (a : ℤ) :
    Weight.χ k (deg (rise i a)-1) = Weight.χ k (deg i-1) := by
  rw [rise_degree]
  exact Weight.sign_congr (by omega)

omit [Fintype I] [DecidableEq I] in
theorem rise_eps (k : Type) [Field k] (i j : Key I) (a b : ℤ) :
    Weight.eps k (deg (rise i a)) (deg (rise j b)) = Weight.eps k (deg i) (deg j) := by
  rw [rise_degree,rise_degree]
  exact Weight.sign_congr (Weight.sign_compose (by omega) (by omega))

theorem rise_lane (hw : 1 < W) (i j t : Key I) (a b : ℤ) :
    rise t (a+b) ∈ lane I hw (deg (rise i a)+deg (rise j b))
      (Weight.wt W (rise i a)+Weight.wt W (rise j b)) ↔
    t ∈ lane I hw (deg i+deg j) (Weight.wt W i + Weight.wt W j) := by
  simp only [lane_iff,rise_degree,rise_wt,mul_add]
  omega

theorem reduce_rise (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (i j : Key I) (a b : ℤ) (ks : List (Key I)) :
    reducePair hw R o (rise i a) (rise j b) ks =
      ∑ t ∈ lane I hw (deg i+deg j) (Weight.wt W i + Weight.wt W j),
        Weight.entry (rise t (a+b)) (pair o k (rise i a) (rise j b)) •
          R (rise t (a+b)::ks) := by
  rw [reducePair]
  symm
  refine sum_bij' (fun t _ => rise t (a+b)) (fun t _ => rise t (-(a+b)))
    (fun t h => (rise_lane hw i j t a b).mpr h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t h
    apply (rise_lane hw i j _ a b).mp
    simpa only [rise_add,neg_add_cancel,rise_zero] using h
  · intro t _
    dsimp only
    rw [rise_add,add_neg_cancel,rise_zero]
  · intro t _
    dsimp only
    rw [rise_add,neg_add_cancel,rise_zero]

#print axioms rise_degree
#print axioms rise_wt
#print axioms rise_sign
#print axioms rise_eps
#print axioms rise_lane
#print axioms reduce_rise
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
