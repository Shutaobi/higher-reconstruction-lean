import HigherReconstruction.HHAngularCFOrderSum
import HigherReconstruction.HHAngularAxisCocycle

/-! The Koszul sign of permuting the ordered products of actual
homogeneous Laurent exterior coefficients. The exponent is computed
from the original vertex address order; it is not a sign supplied
along with the permutation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1550000

def cfActualVertexInvPair31 (d : Vertex b m → ℤ) (a t : Vertex b m) : ℤ :=
  if address a < address t then d a*d t else 0

def cfActualVertexInv31 (d : Vertex b m → ℤ) (l : List (Vertex b m)) : ℤ :=
  orderSum (cfActualVertexInvPair31 d) l

theorem cfActualVertexInv_consDiff31 (d : Vertex b m → ℤ) (a : Vertex b m)
    {l₁ l₂ : List (Vertex b m)} (h : l₁.Perm l₂) :
    cfActualVertexInv31 d (a::l₁)-cfActualVertexInv31 d (a::l₂) =
      cfActualVertexInv31 d l₁-cfActualVertexInv31 d l₂ := by
  have hs := (h.map (fun i => cfActualVertexInvPair31 d i a)).sum_eq
  simp only [cfActualVertexInv31,orderSum]
  rw [hs]
  ring

omit [CharZero k] in
theorem cfActualVertexInv_signNeg31 (a : ℤ) :
    koszulSign k (-a) = koszulSign k a := by
  unfold koszulSign
  rw [show (-a)%2 = a%2 by omega]

omit [CharZero k] in
theorem cfActualVertexInv_swapSign31 (d : Vertex b m → ℤ) (x y : Vertex b m)
    (l : List (Vertex b m)) (h : x≠y) :
    koszulSign k (cfActualVertexInv31 d (y::x::l)-cfActualVertexInv31 d (x::y::l)) =
      koszulSign k (d y*d x) := by
  have e := order_swap (cfActualVertexInvPair31 d) [] y x l
  simp only [List.nil_append] at e
  have he : cfActualVertexInv31 d (y::x::l)-cfActualVertexInv31 d (x::y::l) =
      cfActualVertexInvPair31 d x y-cfActualVertexInvPair31 d y x := by
    unfold cfActualVertexInv31
    omega
  rw [he]
  rcases lt_or_gt_of_ne (fun hxy => h (address_injective hxy)) with hxy | hyx
  · simp only [cfActualVertexInvPair31,if_pos hxy,if_neg (not_lt.mpr hxy.le),sub_zero]
    rw [mul_comm]
  · simp only [cfActualVertexInvPair31,if_neg (not_lt.mpr hyx.le),if_pos hyx,zero_sub]
    exact cfActualVertexInv_signNeg31 _

#print axioms cfActualVertexInv_consDiff31
#print axioms cfActualVertexInv_swapSign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
