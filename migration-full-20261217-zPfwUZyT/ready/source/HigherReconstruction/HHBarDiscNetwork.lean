import HigherReconstruction.HHBarDiscSupport
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! The complete arity-by-arity graph sum. No assumed filtration on
these arrays. Any finite list of effective summands may occur at each arity.
We keep ordered sums rather than quotienting graphs by output terms. -/

namespace Graph
variable {T : Palette k I}

def correction (G : List (Summand T)) (w : List T.S) :=
  (G.map (fun J => J.eval w)).sum

theorem witness {G : List (Summand T)} {w : List T.S} {a : T.S}
    (ha : a ∈ (correction G w).support) :
    ∃ J ∈ G, a ∈ (J.eval w).support := by
  induction G with
  | nil => simp [correction] at ha
  | cons J G ih =>
    by_cases e : a ∈ (J.eval w).support
    · exact ⟨J,List.mem_cons_self,e⟩
    simp only [Finsupp.mem_support_iff,not_not] at e
    change a ∈ (J.eval w + correction G w).support at ha
    rw [Finsupp.mem_support_iff,Finsupp.add_apply,e,zero_add] at ha
    obtain ⟨K,t,v⟩ := ih (Finsupp.mem_support_iff.mpr ha)
    exact ⟨K,List.mem_cons_of_mem _ t,v⟩

theorem properties {G : List (Summand T)} {w : List T.S} {a : T.S}
    (ha : a ∈ (correction G w).support) : 3 ≤ w.length ∧
      T.g a ≡ degree T.g w + 1 [ZMOD 2] ∧ T.g a ≤ degree T.g w - 1 := by
  obtain ⟨J,_,e⟩ := witness ha
  obtain ⟨n,p⟩ := J.support e
  have v := J.shape.active
  unfold Int.ModEq
  omega

theorem vanish (G : List (Summand T)) {w : List T.S} (h : w.length < 3) :
    correction G w = 0 := by
  apply Finsupp.ext
  intro a
  change correction G w a = 0
  by_contra e
  exact (not_le.mpr h) (properties (Finsupp.mem_support_iff.mpr e)).1

theorem unit (G : List (Summand T)) {w : List T.S} (h : T.u ∈ w) :
    correction G w = 0 := by
  induction G with
  | nil => rfl
  | cons J G ih =>
    change J.eval w + correction G w = _
    rw [J.unit h,ih,add_zero]

structure Network (T : Palette k I) where
  terms : ℕ → List (Summand T)

namespace Network
variable (N : Network T)

def m (w : List T.S) : Letters k T.S :=
  match w with
  | [a,b] => koszulSign k (T.g a) • T.times a b + correction (N.terms 2) [a,b]
  | _ => correction (N.terms w.length) w

theorem minimal : T.Minimal N.m where
  zero a := vanish _ (w:=[a]) (by simp)
  pair i j := by
    rw [m,vanish _ (w:=[i,j]) (by simp),add_zero]

theorem higher {w : List T.S} (h : 3 ≤ w.length) :
    N.m w = correction (N.terms w.length) w := by
  unfold m
  split
  · simp at h
  · rfl

theorem grade : Unfold.Parity T.g T.g 1 N.m := by
  classical
  intro w a ha
  unfold m at ha
  split at ha
  · rename_i i j
    rw [vanish _ (w:=[i,j]) (by simp),add_zero] at ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.support_smul ha))
    have e := T.product_grade i j z hz
    rw [Unfold.wt,T.product_zero i j z hz,mul_zero,add_zero] at e
    simp only [BarTriangular.degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e]
    exact Int.ModEq.refl _
  · exact (properties ha).2.1

theorem super (sq : (insertionBar T.g N.m).comp (insertionBar T.g N.m) = 0) :
    T.Super (Smith.adjust T.g N.m) := by
  refine T.super_of_left N.minimal N.grade sq ?_ ?_
  · intro w e i
    rw [N.higher e,unit _ i]
  · intro w e a ha
    rw [N.higher e] at ha
    exact (properties ha).2.2

end Network
end Graph

#print axioms Graph.properties
#print axioms Graph.Network.grade
#print axioms Graph.Network.super
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
