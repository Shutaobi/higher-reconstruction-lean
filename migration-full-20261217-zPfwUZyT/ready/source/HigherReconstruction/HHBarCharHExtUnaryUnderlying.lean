import HigherReconstruction.HHBarCharHExtUnaryDecode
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
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    (T : Frame D) (S : Frame E) (c : List T.B → Letters k S.B)
def underlying (u : Function.Bijective (unary c)) : X ≃ₗ[k] Y :=
  T.basis.repr.trans ((LinearEquiv.ofBijective (unary c) u).trans S.decode)

variable (u : Function.Bijective (unary c)) (gc : Graded T.g S.g c)

theorem underlying_basis (i : T.B) :
    underlying T S c u (T.basis i) = S.decode (c [i]) := by
  change S.decode (unary c (T.basis.repr (T.basis i))) = _
  rw [Module.Basis.repr_self,unary_single]

include gc in
theorem letter_grade (i : T.B) : underlying T S c u (T.basis i) ∈ E.w (T.g i+1) := by
  rw [underlying_basis]
  refine S.decoded _ ?_
  intro j hj
  have e := gc [i] (by simp) j hj
  simpa [BarTriangular.degree] using e

include gc in
theorem commute (n : ℤ) :
    (Frame.pick (D:=E) n).comp (underlying T S c u).toLinearMap =
      (underlying T S c u).toLinearMap.comp (Frame.pick (D:=D) n) := by
  apply T.basis.ext
  intro i
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [Frame.pick_weight n (T.degree i),Frame.pick_weight n (letter_grade T S c u gc i)]
  split <;> simp

theorem pick_mem (D : Weights P) (n : ℤ) (x : X) : Frame.pick (D:=D) n x ∈ D.w n := by
  have h : x ∈ ⨆ i,D.w i := by rw [D.direct.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction D.w (motive:=fun y => Frame.pick (D:=D) n y ∈ D.w n) h ?_ ?_ ?_
  · intro a y hy;rw [Frame.pick_weight _ hy];split
    · next e => rwa [←e]
    · exact Submodule.zero_mem _
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

include gc in
theorem grade_iff (n : ℤ) (x : X) : x ∈ D.w n ↔ underlying T S c u x ∈ E.w n := by
  have e : Frame.pick (D:=E) n (underlying T S c u x) =
      underlying T S c u (Frame.pick (D:=D) n x) :=
    LinearMap.congr_fun (commute T S c u gc n) x
  constructor
  · intro h
    rw [Frame.pick_weight n h,if_pos rfl] at e
    exact e ▸ (pick_mem E n (underlying T S c u x))
  · intro h
    rw [Frame.pick_weight n h,if_pos rfl] at e
    exact ((underlying T S c u).injective e.symm) ▸ (pick_mem D n x)

#print axioms grade_iff
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
