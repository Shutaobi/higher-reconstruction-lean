import HigherReconstruction.DiagonalSupportMatched
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace Concrete
open Family
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    {u v : End k I} {S : Finset I} (h : S ⊆ T)
    {a d : k → ordinary k I}
set_option maxRecDepth 4500


variable (f : _root_.Polynomial k)

/-- Now the terminal object is an actual framed matrix factorization.
We retain the polynomial identity to specialize a single permutation of
the cubic words at an arbitrary scalar (including -1). -/
def Made (u : End k I) : Prop :=
  ∃ Y : Twist (base M h), Y.w = sectionP f u ∧
    Cones.Generated (PointRecovery.point hb) (atParam hb M t h Y).object

def Piece (u : End k I) : Prop :=
  u ∈ central k T ∧ wt 1 u ∧ ∀ y : End k I,
    y ∈ central k T → wt 1 y → Made hb M t h f y → Made hb M t h f (y+u)

theorem start : Piece hb M t h f 0 := by
  refine ⟨zero_mem _,degree.zero _ _ _,?_⟩
  intro y _ _ a
  rwa [add_zero]

theorem plus (a : Piece hb M t h f u) (b : Piece hb M t h f v) :
    Piece hb M t h f (u+v) := by
  refine ⟨(central k T).add_mem a.1 b.1,degree.add a.2.1 b.2.1,?_⟩
  intro y hy gy z
  rw [←add_assoc]
  exact b.2.2 (y+u) ((central k T).add_mem hy a.1) (degree.add gy a.2.1) (a.2.2 y hy gy z)

theorem factor (hu : u ∈ central k T) (gu : wt 1 u)
    (hv : v ∈ central k T) (gv : wt 0 v) (ev : v*v=0) :
    Piece hb M t h f (u*v) := by
  have hm : u*v ∈ central k T := mul_mem hu hv
  have gm : wt 1 (u*v) := degree.mul gu gv
  refine ⟨hm,gm,?_⟩
  rintro y hy gy ⟨Y,eY,hY⟩
  let N := Family.twist M h f ((central k T).add_mem hy hm) (degree.add gy gm)
  have d : N.w = sectionP f (y+u*v) := rfl
  have P : Perturb Y N (sectionP f u) (sectionP 1 v) := by
    refine ⟨Family.grade M h f hu gu,Family.grade M h 1 hv gv,
      Family.closed M h f hu,Family.closed M h 1 hv,self_annihilation f hu gu,
      zero_even ev,(by_even f hu gv hv).symm,?_,?_,?_⟩
    · rw [eY]; exact by_odd f hy gy hu gu
    · rw [eY]; exact by_even f hy gv hv
    · rw [d,eY,sectionP_add,sectionP_product]
  exact ⟨N,d,step hb t P hY⟩

theorem letter (w : List T) (q : ℤ) (c : k) (l : 3 ≤ w.length) (e : 2*q+(w.length:ℤ)=1) :
    Piece hb M t h f (part w q c) := by
  match w with
  | [] => simp at l
  | [i] => simp at l
  | i::j::w =>
    have gv := part_wt (j::w) q c
    have g : 2*q+((j::w).length:ℤ) = 0 := by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one] at e
      omega
    rw [g] at gv
    rw [O.part_cons]
    exact factor hb M t h f (cube_central (Point.mono_single (omitted0 k T) i))
      (contraction_wt i) (part_central (j::w) q c) gv (even_word_zero j w q c)

theorem every (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) :
    Piece hb M t h f u :=
  part_induction (Piece hb M t h f) 1 hu gu (start hb M t h f)
    (fun _ _ i j => plus hb M t h f i j) (letter hb M t h f)

#print axioms factor
#print axioms every
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
