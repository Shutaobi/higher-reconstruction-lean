import HigherReconstruction.HHBarCharHExtUnaryWeights
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
variable {A : Type v} [Ring A] [Module k A]

/-- A simultaneous basis over k containing the unit. Integer indices are
suspended, exterior counts are not; each element has finite support. -/
structure Frame {P : Layers k A} (D : Weights P) where
  B : Type v
  basis : Module.Basis B k A
  e : B → ℕ
  g : B → ℤ
  order : ∀ i, basis i ∈ P.slice (e i)
  degree : ∀ i, basis i ∈ D.w (g i+1)
  u : B
  one : basis u = 1

namespace Frame
variable {P : Layers k A} {D : Weights P}

def choose (D : Weights P) (unit : (1:A) ≠ 0)
    (p : (1:A) ∈ P.slice 0) (d : (1:A) ∈ D.w 0) : Frame D := by
  let t := {x : A | ∃ r : ℕ × ℤ, x ∈ P.slice r.1 ∧ x ∈ D.w r.2}
  have one : {(1:A)} ⊆ t := Set.singleton_subset_iff.mpr ⟨(0,0),p,d⟩
  have all : ⊤ ≤ Submodule.span k t := by
    rw [← D.direct.submodule_iSup_eq_top]
    refine iSup_le fun i x hx => ?_
    exact (show (⨆ a, P.slice a ⊓ D.w i) ≤ Submodule.span k t from
      iSup_le fun a z hz => Submodule.subset_span ⟨(a,i),hz⟩) (D.joint hx)
  let l : LinearIndepOn k id {(1:A)} := LinearIndepOn.singleton k unit
  let J := l.extend one
  let b := Module.Basis.extendLe l one all
  let u : J := ⟨1,l.subset_extend one (Set.mem_singleton 1)⟩
  have ok : ∀ i, ∃ r : ℕ × ℤ, b i ∈ P.slice r.1 ∧ b i ∈ D.w r.2 :=
    fun i => Module.Basis.extendLe_subset l one all (Set.mem_range_self i)
  refine ⟨J,b,fun i => (Classical.choose (ok i)).1,fun i => (Classical.choose (ok i)).2-1,
    fun i => (Classical.choose_spec (ok i)).1,?_,u,Module.Basis.extendLe_apply_self _ _ _ _⟩
  intro i
  rw [sub_add_cancel]
  exact (Classical.choose_spec (ok i)).2

variable (T : Frame D)

theorem coord (i : T.B) : (T.basis.coord i).comp (P.project (T.e i)) = T.basis.coord i := by
  apply T.basis.ext
  intro j
  rw [LinearMap.comp_apply,P.project_slice _ (T.order j)]
  split
  · rfl
  · next ne =>
    rw [map_zero]
    change 0 = T.basis.repr (T.basis j) i
    have e : i ≠ j := fun h => ne (congrArg T.e h.symm)
    rw [Module.Basis.repr_self,Finsupp.single_eq_of_ne e]

theorem coefficient {x : A} (h : x ∈ P.tail a) (i : T.B)
    (he : T.e i<a) : T.basis.repr x i = 0 := by
  change T.basis.coord i x = 0
  rw [← T.coord i,LinearMap.comp_apply]
  have z : P.project (T.e i) x = 0 := by
    refine P.reduce (fun y => P.project (T.e i) y = 0) h ?_ (map_zero _) ?_
    · intro b eb y hy
      rw [P.project_slice _ hy,if_neg (show b ≠ T.e i by omega)]
    · intro y z hy hz;rw [map_add,hy,hz,add_zero]
  rw [z,map_zero]

def encode (f : Module.End k A) : Module.End k (T.B →₀ k) :=
  T.basis.repr.toLinearMap.comp (f.comp T.basis.repr.symm.toLinearMap)

theorem encode_apply (f : Module.End k A) (i : T.B) :
    T.encode f (Finsupp.single i 1) = T.basis.repr (f (T.basis i)) := by
  change T.basis.repr (f (T.basis.repr.symm _)) = _
  rw [← T.basis.repr_self i,LinearEquiv.symm_apply_apply]

/-- Coefficient-level positivity in the exact format of UnaryPositive. -/
theorem positive (f : Module.End k A)
    (h : ∀ {a x}, x ∈ P.tail a → f x-x ∈ P.tail (a+1))
    (i j : T.B)
    (u : (T.encode f (Finsupp.single i 1)) j - (Finsupp.single i (1:k)) j ≠ 0) :
    T.e i < T.e j := by
  by_contra! he
  have v := T.coefficient (h (P.part le_rfl (T.order i))) j (Nat.lt_succ_of_le he)
  rw [map_sub,Finsupp.sub_apply,Module.Basis.repr_self] at v
  exact u (by rw [T.encode_apply];exact v)

#print axioms choose
#print axioms positive
end Frame
end Unary
end HExt
end HigherReconstruction.Characteristic.K
