import HigherReconstruction.HHBarCharHExtConclude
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

section Dilation
variable (L : Module.End k X) (t : ℕ → k)

def cut (i : ℕ) : Module.End k X := L - t i • LinearMap.id

theorem cut_apply (i : ℕ) (x : X) : cut L t i x = L x - t i • x := rfl

theorem cut_comm (i j : ℕ) (x : X) :
    cut L t i (cut L t j x) = cut L t j (cut L t i x) := by
  simp only [cut_apply,map_sub,map_smul,smul_sub,smul_smul]
  rw [mul_comm (t i) (t j)]
  abel

def wipe : List ℕ → Module.End k X
  | [] => LinearMap.id
  | i::s => (cut L t i).comp (wipe s)

theorem wipe_app (s u : List ℕ) (x : X) :
    wipe L t (s++u) x = wipe L t s (wipe L t u x) := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.cons_append,wipe,LinearMap.comp_apply,ih]

theorem wipe_cut (s : List ℕ) (i : ℕ) (x : X) :
    wipe L t s (cut L t i x) = cut L t i (wipe L t s x) := by
  induction s with
  | nil => rfl
  | cons j s ih => rw [wipe,LinearMap.comp_apply,LinearMap.comp_apply,ih,cut_comm]

theorem wipe_comm (s u : List ℕ) (x : X) :
    wipe L t s (wipe L t u x) = wipe L t u (wipe L t s x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [wipe,LinearMap.comp_apply,LinearMap.comp_apply,wipe_cut,ih]

def killed (a : ℕ) (x : X) : Prop := ∃ s : List ℕ, a ∉ s ∧ wipe L t s x = 0

theorem killed_zero (a : ℕ) : killed L t a 0 := ⟨[],by simp,rfl⟩

theorem killed_add (hx : killed L t a x) (hy : killed L t a y) : killed L t a (x+y) := by
  obtain ⟨s,As,hs⟩ := hx
  obtain ⟨u,Au,hu⟩ := hy
  refine ⟨s++u,by simp [As,Au],?_⟩
  rw [map_add,wipe_app,wipe_comm,hs,map_zero,wipe_app,hu,map_zero,zero_add]

theorem killed_other (hx : L x = t b • x) (e : b ≠ a) : killed L t a x := by
  refine ⟨[b],by simp [Ne.symm e],?_⟩
  change L x - t b • x = 0
  rw [hx,sub_self]

theorem killed_self (ht : Function.Injective t) (hx : L x = t a • x)
    (g : killed L t a x) : x=0 := by
  obtain ⟨s,As,hs⟩ := g
  induction s with
  | nil => exact hs
  | cons i s ih =>
    rw [List.mem_cons,not_or] at As
    apply ih As.2
    rw [wipe,LinearMap.comp_apply,← wipe_cut,cut_apply,hx,← sub_smul,map_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (fun h => As.1 (ht h)))

theorem eigen_independent (ht : Function.Injective t) (S : ℕ → Submodule k X)
    (hS : ∀ n, ∀ x ∈ S n, L x = t n • x) : iSupIndep S := by
  intro n
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  apply killed_self L t ht (hS n x hx)
  refine Submodule.iSup_induction (fun p => ⨆ (_ : p≠n), S p)
    (motive:=killed L t n) hy ?_ (killed_zero L t n) (fun _ _ => killed_add L t)
  intro p z hz
  exact Submodule.iSup_induction (fun _ : p≠n => S p)
    (motive:=killed L t n) hz (fun e y h => killed_other L t (hS p y h) e)
    (killed_zero L t n) (fun _ _ => killed_add L t)

#print axioms eigen_independent
end Dilation
end Unary
end HExt
end HigherReconstruction.Characteristic.K
