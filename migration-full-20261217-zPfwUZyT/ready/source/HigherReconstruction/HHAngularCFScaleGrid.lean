import HigherReconstruction.HHAngularCFScaleBrace

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration


namespace ChartScale
variable (t : kˣ)

variable (F : Grid.Table P) (o : Weight.Labels I) (w : List (E P))
  (hw : 1 < W)
open Grid

def rescale : Grid.Table P := fun js => dial t js.length (F js)

theorem outside_scale (js ks : List (Key I)) :
    outside (rescale t F) js ks w =
      boundary t (js.length+ks.length) w.length • outside F js ks w := by
  simp only [Grid.outside,br,rescale,Pi.smul_apply]
  rw [bracket,smul_comm]

/-- In the unnormalized convention the inner C₂ contributes the missing
angle on the source side. This is the outer factor alone. -/
def sourceFactor (a m : ℕ) : k := (t:k) ^ (2*(a:ℤ)+(m:ℤ)-4)

theorem circle (n m : ℕ) : (t:k) * sourceFactor t n m = boundary t n m := by
  rw [sourceFactor,boundary,show 2*(n:ℤ)+(m:ℤ)-3 = (2*(n:ℤ)+(m:ℤ)-4)+1 by omega,
    zpow_add₀ t.ne_zero,zpow_one,mul_comm]

theorem inside_scale (js ks : List (Key I)) :
    inside hw (rescale t F) o js ks w =
      sourceFactor t (js.length+ks.length) w.length • inside hw F o js ks w := by
  match js with
  | [] | [_] | _::_::_::_ => simp [inside]
  | [i,j] =>
    simp only [inside,reducePair,Pi.smul_apply,sum_apply,rescale,dial,smul_sum]
    apply sum_congr rfl
    intro x _
    rw [smul_comm]
    have h : factor t (x::ks).length w.length = sourceFactor t ([i,j].length + ks.length) w.length := by
      rw [factor,sourceFactor,dimension]
      congr 1
      simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
      omega
    rw [h]

theorem blocks (X : Fin n → Key I) (s : Finset (Fin n)) :
    (sublist X s).length + (sublist X sᶜ).length = n := by
  rw [sublist,sublist,List.length_map,List.length_map,Grid.Sym.order_length,
    Grid.Sym.order_length,Finset.card_add_card_compl,Fintype.card_fin]

theorem lhs_scale (X : Fin n → Key I) :
    Grid.LHS (rescale t F) X w =
      boundary t n w.length • Grid.LHS F X w := by
  simp only [Grid.LHS,Pi.add_apply,Pi.smul_apply,sum_apply,smul_add,
    outside_scale,blocks]
  rw [rescale,differential,List.length_ofFn]
  congr 1
  rw [smul_comm (boundary t n _)]
  congr 1
  rw [smul_sum]
  apply sum_congr rfl
  intro s _
  rw [smul_comm]

theorem rhs_scale (X : Fin n → Key I) :
    Grid.RHS hw (rescale t F) o X w =
      sourceFactor t n w.length • Grid.RHS hw F o X w := by
  simp only [Grid.RHS,Pi.smul_apply,sum_apply,smul_sum,inside_scale,blocks]
  apply sum_congr rfl
  intro s _
  rw [smul_comm]

theorem average_scale :
    Grid.Sym.average (rescale t F) = rescale t (Grid.Sym.average F) := by
  funext js w
  obtain ⟨n,X,rfl⟩ : ∃ n,∃ X : Fin n → Key I,js = List.ofFn X :=
    ⟨_,js.get,(List.ofFn_get js).symm⟩
  rw [Grid.Sym.average_at,rescale,dial,Grid.Sym.average_at]
  simp only [rescale,dial,List.length_ofFn,Pi.smul_apply,sum_apply]
  rw [smul_comm (factor t n _)]
  congr 1
  rw [smul_sum]
  apply sum_congr rfl
  intro s _
  rw [smul_comm]

#print axioms outside_scale
#print axioms circle
#print axioms inside_scale
#print axioms blocks
#print axioms lhs_scale
#print axioms rhs_scale
#print axioms average_scale
end ChartScale
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
