import HigherReconstruction.HHBarCharHExtProjection
import HigherReconstruction.HHBarCharHExtLength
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

theorem wedge_nil_iff (x : Exterior k I) : IsNilpotent x ↔ aug x = 0 := by
  constructor
  · rintro ⟨m,h⟩
    exact Laurent.domain _ ⟨m,by rw [← map_pow,h,map_zero]⟩
  · exact fun h => ⟨_,wedge_nil h⟩

theorem wedge_product (w : List (Exterior k I)) (hw : ∀ z ∈ w, IsNilpotent z) :
    lengthAt w.length w.prod := by
  induction w with
  | nil => exact total _
  | cons x w ih =>
    rw [List.prod_cons,List.length_cons,add_comm]
    exact (positive ((wedge_nil_iff x).mp (hw x (by simp)))).mul
      (ih (fun y hy => hw y (by simp [hy])))

theorem wedge_vanish (w : List (Exterior k I)) (hw : ∀ z ∈ w, IsNilpotent z)
    (h : Fintype.card I < w.length) : w.prod=0 := (wedge_product w hw).out h

theorem wedge_odd_no {x : Exterior k I} (h : x ∈ piece k I n) (hn : 2*(n/2)≠n) :
    ¬IsUnit x := by
  intro hx
  have t : IsUnit (aug x) := hx.map aug
  exact t.ne_zero (odd_aug h hn)

namespace Clifford
def high (n : ℕ) (x : Clifford k I) := lengthAt n x.fst ∧ lengthAt n x.snd

theorem high_succ {m : ℕ} {x y : Clifford k I} (hx : high m x)
    (hy : projection k I y = 0) : high (m+1) (x*y) := by
  obtain ⟨h,t⟩ := (projection_zero y).mp hy
  have hs : aug (KoszulWick.sign y.fst) = 0 := (aug_sign _).trans h
  have ts : aug (KoszulWick.sign y.snd) = 0 := (aug_sign _).trans t
  rw [high,fst_mul,snd_mul]
  exact ⟨(hx.1.mul (positive h)).add ((hx.2.mul (positive ts)).smul _),
    (hx.1.mul (positive t)).add (hx.2.mul (positive hs))⟩

theorem high_out {m : ℕ} {x : Clifford k I} (hx : high m x) (h : Fintype.card I < m) :
    x=0 := ext (hx.1.out h) (hx.2.out h)

theorem clipped {x : Clifford k I} (h : projection k I x = 0) :
    x^(Fintype.card I+1)=0 := by
  have g (m : ℕ) : high m (x^m) := by
    induction m with
    | zero => exact ⟨total _,total _⟩
    | succ m ih => rw [pow_succ];exact high_succ ih h
  exact high_out (g _) (Nat.lt_succ_self _)

theorem nil_iff (x : Clifford k I) : IsNilpotent x ↔ projection k I x = 0 := by
  constructor
  · rintro ⟨m,h⟩
    exact Laurent.domain _ ⟨m,by rw [← map_pow,h,map_zero]⟩
  · exact fun h => ⟨_,clipped h⟩

theorem product (w : List (Clifford k I)) (hw : ∀ z ∈ w, IsNilpotent z) :
    high w.length w.prod := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨total _,total _⟩
  | append_singleton w x ih =>
    rw [List.prod_append,List.prod_singleton,List.length_append,List.length_singleton]
    exact high_succ (ih fun y hy => hw y (by simp [hy])) ((nil_iff x).mp (hw x (by simp)))

theorem vanish (w : List (Clifford k I)) (hw : ∀ z ∈ w, IsNilpotent z)
    (h : Fintype.card I < w.length) : w.prod=0 := high_out (product w hw) h

#print axioms wedge_vanish
#print axioms nil_iff
#print axioms vanish
#print axioms wedge_odd_no
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
