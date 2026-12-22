import HigherReconstruction.HHBarCharCellLetters

/-! Every exterior monomial of weight one and length ≥3 is an
allowed perturbation. A finite sum is handled one strict shear at
a time; nothing is asserted merely up to a boundary. -/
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

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

open Polys
namespace Family
variable [CharZero k] (M : Omission T b) (h : S ⊆ T)
  {u v : End k I} (f : _root_.Polynomial k)
set_option maxHeartbeats 650000

open HigherReconstruction.Characteristic.Envelope (Twist Cell)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)


def InClosure (u : End k I) : Prop :=
  ∃ Y : Twist (base M h), Y.w = sectionP f u ∧
    (Twist.empty (base M h)).cell.Thick Y.cell

def Step (u : End k I) : Prop :=
  u ∈ central k T ∧ wt 1 u ∧ ∀ y : End k I,
    y ∈ central k T → wt 1 y → InClosure M h f y → InClosure M h f (y+u)

theorem zero : Step M h f 0 := by
  refine ⟨zero_mem _,degree.zero _ _ _,?_⟩
  intro y _ _ a
  rwa [add_zero]

theorem add (a : Step M h f u) (b : Step M h f v) : Step M h f (u+v) := by
  refine ⟨(central k T).add_mem a.1 b.1,degree.add a.2.1 b.2.1,?_⟩
  intro y hy gy z
  rw [←add_assoc]
  exact b.2.2 (y+u) ((central k T).add_mem hy a.1) (degree.add gy a.2.1) (a.2.2 y hy gy z)

theorem product (hu : u ∈ central k T) (gu : wt 1 u)
    (hv : v ∈ central k T) (gv : wt 0 v) (ev : v*v=0) :
    Step M h f (u*v) := by
  have hm : u*v ∈ central k T := mul_mem hu hv
  have gm : wt 1 (u*v) := degree.mul gu gv
  refine ⟨hm,gm,?_⟩
  rintro y hy gy ⟨Y,eY,hY⟩
  let N := twist M h f ((central k T).add_mem hy hm) (degree.add gy gm)
  have d : N.w = sectionP f (y+u*v) := rfl
  have P : Perturb Y N (sectionP f u) (sectionP 1 v) := by
    refine ⟨grade M h f hu gu,grade M h 1 hv gv,
      closed M h f hu,closed M h 1 hv,self_annihilation f hu gu,
      zero_even ev,(by_even f hu gv hv).symm,?_,?_,?_⟩
    · rw [eY]; exact by_odd f hy gy hu gu
    · rw [eY]; exact by_even f hy gv hv
    · rw [d,eY,sectionP_add,sectionP_product]
  exact ⟨N,d,P.step hY⟩

theorem word (w : List T) (q : ℤ) (c : k) (l : 3 ≤ w.length) (e : 2*q+(w.length:ℤ)=1) :
    Step M h f (part w q c) := by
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
    exact product M h f (cube_central (Point.mono_single (omitted0 k T) i))
      (contraction_wt i) (part_central (j::w) q c) gv (even_word_zero j w q c)

theorem decompose (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) :
    Step M h f u :=
  part_induction (Step M h f) 1 hu gu (zero M h f)
    (fun _ _ a b => add M h f a b) (word M h f)

theorem thick (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) :
    (Twist.empty (base M h)).cell.Thick (twist M h f (cube_central hu) gu).cell := by
  have e : InClosure M h f 0 := by
    refine ⟨Twist.empty _,?_,.self⟩
    change (0 : k → ordinary k I) = sectionP f 0
    funext t
    rw [sectionP,map_zero,smul_zero];rfl
  have a := (decompose M h f hu gu).2.2 0 (zero_mem _) (degree.zero _ _ _) e
  rw [zero_add] at a
  obtain ⟨⟨w,hw,dw⟩,hw',hw''⟩ := a
  change w = sectionP f u at hw'
  subst w
  exact hw''

#print axioms product
#print axioms decompose
#print axioms thick
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
