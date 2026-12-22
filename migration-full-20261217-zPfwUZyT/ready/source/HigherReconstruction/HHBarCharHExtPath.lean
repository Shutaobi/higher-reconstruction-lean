import HigherReconstruction.HHBarCharHExtRead
import HigherReconstruction.DiagonalMoritaPath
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

namespace Intrinsic
open PointRecovery.Morita
variable {A B C : DiagonalDGA.Algebra.{u,v} k}

abbrev unitH (A : DiagonalDGA.Algebra.{u,v} k) : H A.c 0 := cls A.c 0 ⟨A.u,A.du⟩

structure HEquiv (A B : DiagonalDGA.Algebra.{u,v} k) where
  e : ∀ n, H A.c n ≃ₗ[k] H B.c n
  one : e 0 (unitH A) = unitH B
  mul : ∀ {p q} (x : H A.c p) (y : H A.c q),
    e (p+q) (A.classMul x y) = B.classMul (e p x) (e q y)

namespace HEquiv

def symm (s : HEquiv A B) : HEquiv B A where
  e n := (s.e n).symm
  one := (s.e 0).symm_apply_eq.mpr s.one.symm
  mul x y := by
    apply (s.e _).injective
    rw [LinearEquiv.apply_symm_apply,s.mul,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

def trans (s : HEquiv A B) (t : HEquiv B C) : HEquiv A C where
  e n := (s.e n).trans (t.e n)
  one := by rw [LinearEquiv.trans_apply,s.one,t.one]
  mul x y := by simp only [LinearEquiv.trans_apply,s.mul,t.mul]

variable (f : Morphism (RingHom.id k) A B)
theorem arrow_one : onH f.f 0 (unitH A) = unitH B := by
  unfold unitH
  rw [onH_cls]
  exact congrArg (cls B.c 0) (Subtype.ext f.one)

theorem arrow_mul (x : H A.c p) (y : H A.c q) :
    onH f.f (p+q) (A.classMul x y) = B.classMul (onH f.f p x) (onH f.f q y) := by
  obtain ⟨x,rfl⟩ := (exacts A.c p).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts A.c q).mkQ_surjective y
  change onH f.f (p+q) (A.classMul (cls A.c p x) (cls A.c q y)) =
    B.classMul (onH f.f p (cls A.c p x)) (onH f.f q (cls A.c q y))
  rw [A.classMul_cls,onH_cls,onH_cls,onH_cls]
  refine Eq.trans ?_ (B.classMul_cls (p:=p) (q:=q) (onCycles f.f p x) (onCycles f.f q y)).symm
  exact congrArg (cls B.c (p+q)) (Subtype.ext (f.mul rfl x.val y.val))

def ofArrow (h : Quasi f.f) : HEquiv A B where
  e n := DiagonalClasses.iso f.f h n
  one := arrow_one f
  mul := arrow_mul f

theorem ofZigzag (z : Zigzag A B) : Nonempty (HEquiv A B) := by
  induction z with
  | right f h => exact ⟨ofArrow f h⟩
  | symm _ ih => exact ih.map symm
  | trans _ _ ih it =>
    obtain ⟨s⟩ := ih
    obtain ⟨t⟩ := it
    exact ⟨s.trans t⟩

#print axioms ofZigzag
#print axioms arrow_mul
end HEquiv
end Intrinsic
end HExt
end HigherReconstruction.Characteristic.K
