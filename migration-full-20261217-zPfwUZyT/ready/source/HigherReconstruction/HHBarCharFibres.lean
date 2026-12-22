import HigherReconstruction.HHBarCharSlice
import HigherReconstruction.HHBarCharPolyMatrix
import HigherReconstruction.HHBarCharExchange
import HigherReconstruction.HHBarCharNormalQuasi

/-!
A quasi-isomorphism on every scalar fibre into the actual morphism
complex. In the equal-parameter case the smaller differential is
independent of the parameter.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

open Polys

namespace Omission
variable (M : Omission T b) (s t : k) [CharZero k]

theorem centrality {x : ordinary k I} (hx : x ∈ good k T n) :
    delta M.W.op x = 0 :=
  Point.odd_moves (omitted k (slot T)) two (fun j => (hx.2 j j.property).1)
    M.W.in_cube M.W.odd

theorem untwisted {x : ordinary k I} (hx : x ∈ good k T n) :
    M.df t t x = delta (D b) x := by
  have he := M.centrality hx
  rw [delta_apply,sub_eq_zero] at he
  exact M.W.central _ x hx.1 (by rw [he,parity_twist n x hx.1])

theorem closed (m : ℤ) (x : ordinary k I) (hx : x ∈ space k T m) :
    overK (M.df s t) x ∈ space k T (m+1) :=
  M.df_good s t (Finset.Subset.refl _) hx

theorem square (x : ordinary k I) : overK (M.df s t) (overK (M.df s t) x) = 0 :=
  M.W.mixed_sq (parameter I s) (parameter I t) x

abbrev reduced := Strata.chain (overK (M.df s t)) (M.square s t)
  (space k T) (M.closed s t)

def full : Cochain.{u,max u v} k where
  X := fun n => (ordinaryK b).X n
  d _ := {
    toFun := fun x => ⟨M.df s t x.val,M.df_wt s t x.property⟩
    map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
    map_smul' := fun r x => Subtype.ext (map_smul (overK (M.df s t)) r x.val) }
  dd _ x := Subtype.ext (M.square s t x.val)

def inclusion : DiagonalTower.Chain (M.reduced s t) (M.full s t) where
  app _ := {
    toFun := fun x => ⟨x.val,x.property.1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  comm _ _ := rfl

theorem quasi : DiagonalTower.Quasi (M.inclusion s t) := by
  constructor
  · intro m y hy
    have h : M.df s t y.val = 0 := congrArg Subtype.val hy
    obtain ⟨u,hu,q⟩ := M.normal s t y.val y.property (by rw [h]; exact (good _ _ _).zero_mem)
    rw [add_sub_cancel_right] at hu
    exact ⟨⟨_,q⟩,Subtype.ext (show M.df s t (y.val - M.df s t u) = 0 by
      rw [map_sub,h,show M.df s t (M.df s t u) = 0 from M.square s t u,sub_zero]),
      ⟨u,hu⟩,Subtype.ext (sub_add_cancel y.val (M.df s t u))⟩
  · rintro m x _ ⟨w,hw⟩
    have e : M.df s t w.val = x.val := congrArg Subtype.val hw
    obtain ⟨u,_,q⟩ := M.normal s t w.val w.property (by rw [e]; exact x.property)
    exact ⟨⟨_,q⟩,Subtype.ext (show M.df s t (w.val - M.df s t u) = x.val by
      rw [map_sub,show M.df s t (M.df s t u) = 0 from M.square s t u,sub_zero,e])⟩

theorem end_quasi : DiagonalTower.Quasi (M.inclusion t t) := M.quasi t t

#print axioms centrality
#print axioms untwisted
#print axioms quasi
end Omission
end Axis
end HigherReconstruction.Characteristic.K
