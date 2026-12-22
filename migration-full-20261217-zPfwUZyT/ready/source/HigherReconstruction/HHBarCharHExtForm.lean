import HigherReconstruction.HHBarCharHExtPath
import HigherReconstruction.HHBarCharHExtDirect
import HigherReconstruction.HHBarCharHExtTransport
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
variable {B C : DiagonalDGA.Algebra.{u,v} k}
    {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]

/-- A genuine presentation of every Hⁿ and its product, with no
prescribed coordinates on the period. -/
structure Form (B : DiagonalDGA.Algebra.{u,v} k) (X : Type*) [Ring X] [Module k X] where
  grade : ℤ → Submodule k X
  direct : DirectSum.IsInternal grade
  read : ∀ n, H B.c n ≃ₗ[k] grade n
  one : (read 0 (unitH B)).val = 1
  mul : ∀ {p q} (x : H B.c p) (y : H B.c q),
    (read (p+q) (B.classMul x y)).val = (read p x).val * (read q y).val

namespace Form
variable (P : Form B X) (Q : Form C Y) (t : HEquiv B C)

theorem induction (T : X → Prop) (z : X)
    (g : ∀ n x, T (P.read n x).val) (o : T 0)
    (a : ∀ x y, T x → T y → T (x+y)) : T z := by
  have hz : z ∈ ⨆ n,P.grade n := by rw [P.direct.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction P.grade (motive:=T) hz ?_ o a
  intro n x hx
  obtain ⟨w,hw⟩ := (P.read n).surjective ⟨x,hx⟩
  have e := g n w
  rwa [hw] at e

def component (n : ℤ) : P.grade n →ₗ[k] Y :=
  (Q.grade n).subtype.comp
    ((((P.read n).symm.trans (t.e n)).trans (Q.read n)).toLinearMap)

def extend : X →ₗ[k] Y :=
  (DirectSum.toModule k ℤ Y (P.component Q t)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P.grade) P.direct).symm.toLinearMap

theorem extend_weight (n : ℤ) (z : P.grade n) : P.extend Q t z.val = P.component Q t n z := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap P.grade) P.direct
  let w := DirectSum.lof k ℤ (fun i => P.grade i) n z
  have e : s w = z.val := DirectSum.coeLinearMap_of P.grade n z
  change DirectSum.toModule k ℤ Y (P.component Q t) (s.symm z.val) = _
  rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]

theorem extend_read (n : ℤ) (z : H B.c n) :
    P.extend Q t (P.read n z).val = (Q.read n (t.e n z)).val := by
  rw [P.extend_weight]
  change (Q.read n (t.e n ((P.read n).symm (P.read n z)))).val = _
  rw [LinearEquiv.symm_apply_apply]

theorem extend_mul (x y : X) :
    P.extend Q t (x*y) = P.extend Q t x * P.extend Q t y := by
  refine P.induction (fun a => P.extend Q t (a*y) = P.extend Q t a * P.extend Q t y)
    x ?_ ?_ ?_
  · intro m a
    let z := (P.read m a).val
    refine P.induction (fun b => P.extend Q t (z*b) = P.extend Q t z * P.extend Q t b)
      y ?_ ?_ ?_
    · intro n b
      dsimp only [z]
      rw [← P.mul,extend_read,t.mul,Q.mul,extend_read,extend_read]
    · dsimp only;rw [mul_zero,map_zero,mul_zero]
    · intro b c h l;rw [mul_add,map_add,h,l,map_add,mul_add]
  · dsimp only;rw [zero_mul,map_zero,zero_mul]
  · intro a b h l;rw [add_mul,map_add,h,l,map_add,add_mul]

#print axioms extend_mul
#print axioms extend_weight
end Form
end Intrinsic
end HExt
end HigherReconstruction.Characteristic.K
