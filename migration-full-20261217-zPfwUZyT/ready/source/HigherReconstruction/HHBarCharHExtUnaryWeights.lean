import HigherReconstruction.HHBarCharHExtUnaryNormalize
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
/-- Compatible integer degree on the same pure exterior splitting. -/
structure Weights (P : Layers k X) where
  w : ℤ → Submodule k X
  direct : DirectSum.IsInternal w
  joint : ∀ {n x}, x ∈ w n → x ∈ ⨆ a,P.slice a ⊓ w n

namespace Weights
variable {P : Layers k X} {Q : Layers k Y} (D : Weights P) (E : Weights Q)

theorem reduce (T : X → Prop) (h : x ∈ D.w n)
    (u : ∀ a y, y ∈ P.slice a → y ∈ D.w n → T y) (o : T 0)
    (f : ∀ x y, T x → T y → T (x+y)) : T x :=
  Submodule.iSup_induction (fun a => P.slice a ⊓ D.w n) (motive:=T)
    (D.joint h) (fun a y g => u a y g.1 g.2) o f

theorem project (a : ℕ) (h : x ∈ D.w n) : P.project a x ∈ D.w n := by
  refine D.reduce (fun y => P.project a y ∈ D.w n) h ?_ ?_ ?_
  · intro b y hy gy;rw [P.project_slice a hy];split
    · exact gy
    · exact Submodule.zero_mem _
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

theorem lead (F : Filtered P Q) (t : ∀ n z, z ∈ D.w n → F.map z ∈ E.w n)
    (h : x ∈ D.w n) : F.lead x ∈ E.w n := by
  refine D.reduce (fun y => F.lead y ∈ E.w n) h ?_ ?_ ?_
  · intro b y hy gy;rw [F.lead_apply hy];exact E.project _ (t n y gy)
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

end Weights

/-- The leading automorphism is a strict isomorphism for both gradings. -/
structure Strict {P : Layers k X} {Q : Layers k Y} (D : Weights P) (E : Weights Q)
    extends Total k X Y where
  order : ∀ {a x}, x ∈ P.slice a ↔ e x ∈ Q.slice a
  grade : ∀ {n x}, x ∈ D.w n ↔ e x ∈ E.w n

namespace Strict
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}

def symm (f : Strict D E) : Strict E D where
  toTotal := f.toTotal.symm
  order := by
    intro a x
    change _ ↔ f.e.symm x ∈ _
    rw [f.order,LinearEquiv.apply_symm_apply]
  grade := by
    intro n x
    change _ ↔ f.e.symm x ∈ _
    rw [f.grade,LinearEquiv.apply_symm_apply]

def ofFiltered (F : Filtered P Q) (G : Filtered Q P)
    (fg : ∀ y, F.map (G.map y) = y) (gf : ∀ x, G.map (F.map x) = x)
    (t : ∀ n z, z ∈ D.w n ↔ F.map z ∈ E.w n) : Strict D E where
  toTotal := F.strictIso G fg gf
  order := by
    intro a z
    change z ∈ P.slice a ↔ F.lead z ∈ Q.slice a
    refine ⟨fun h => F.lead_mem h,fun h => ?_⟩
    have u := G.lead_mem h
    rwa [F.lead_inv G gf] at u
  grade := by
    intro n z
    change z ∈ D.w n ↔ F.lead z ∈ E.w n
    refine ⟨fun h => D.lead E F (fun i x => (t i x).mp) h,fun h => ?_⟩
    have u := E.lead D G (fun i y hy => (t i _).mpr (by rwa [fg])) h
    rwa [F.lead_inv G gf] at u

#print axioms ofFiltered
end Strict
end Unary
end HExt
end HigherReconstruction.Characteristic.K
