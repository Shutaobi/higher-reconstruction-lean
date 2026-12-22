import HigherReconstruction.PeifferCountArrow
/-! # Read the actual Koszul arrow in the coefficient frames -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000

namespace Reverse
variable (a : KoszulModel.Arrow b e g₀ m)


def readings : Rows k I A := fun w => decode b e (degree g₀ w + 1) (a.f w)

theorem member (w : List A) :
    a.f w ∈ target k I e (degree g₀ w + 1) := by
  unfold target
  rw [add_sub_cancel_right]
  by_cases hw : w = []
  · rw [hw,a.empty]; exact Submodule.zero_mem _
  exact fiber_iff.mpr (a.grade w hw)

theorem homogeneous (w : List A) :
    Small.Homogeneous e (degree g₀ w + 1) (readings a w) := by
  obtain ⟨x,hx⟩ := encode_onto b e _ (member a w)
  rw [readings,← hx,decode_encode]
  exact into_grade b e _ x

theorem linear (w : List A) :
    decode b e (degree g₀ w + 1 + 1) (unary (operations b e) (a.f w)) =
      Square.diff b (readings a w) := by
  obtain ⟨x,hx⟩ := encode_onto b e _ (member a w)
  rw [readings,← hx,← encode_d,decode_encode,decode_encode]
  exact into_diff b x

theorem signed {l r w : List A} (h : l++r=w) :
    decode b e (degree g₀ w+1+1) (bil (operations b e) (a.f l) (a.f r)) =
      koszulSign k (degree g₀ l) • Square.product (readings a l) (readings a r) := by
  have s : degree g₀ l+1+(degree g₀ r+1) = degree g₀ w+1+1 := by
    rw [← h,degree_append]; omega
  obtain ⟨x,hx⟩ := encode_onto b e _ (member a l)
  obtain ⟨y,hy⟩ := encode_onto b e _ (member a r)
  rw [readings,readings,← hx,← hy,binary s,add_sub_cancel_right,decode_encode,decode_encode]

theorem weight {n : ℤ} {x : Words k A} (hx : x ∈ BarTriangular.Homogeneous k g₀ n) :
    decode b e (n+1) (taylor a.f x) = weigh (readings a) x := by
  refine by_degree ((decode b e (n+1)).comp (taylor a.f)) (weigh (readings a)) hx ?_
  intro w h
  have hw : taylor a.f (word w) = a.f w := by
    rw [taylor_word]
    cases w
    · exact a.empty.symm
    · rfl
  rw [LinearMap.comp_apply,hw,← h,weigh_word]
  rfl

#print axioms signed
#print axioms weight

end Reverse

end HigherReconstruction.ContactDescent.Small.Bridge

