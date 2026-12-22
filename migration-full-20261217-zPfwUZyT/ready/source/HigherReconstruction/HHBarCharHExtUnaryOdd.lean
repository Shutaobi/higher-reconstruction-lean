import HigherReconstruction.HHBarCharHExtUnaryDilate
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

theorem sign_exact {x : Exterior k I} (hx : x ∈ exactX k I a) :
    KoszulWick.sign x ∈ exactX k I a := by
  have g (w : List I) : KoszulWick.sign (wedge k w) ∈ exactX k I w.length := by
    induction w with
    | nil => change KoszulWick.sign (1 : Exterior k I) ∈ exactX k I 0;rw [map_one];exact in_exact []
    | cons i w ih =>
      rw [wedge_cons,map_mul,theta,CliffordAlgebra.involute_ι,neg_mul,
        List.length_cons,add_comm]
      exact Submodule.neg_mem _ (exact_mul (letter_exact i) ih)
  refine exact_induction (fun z => KoszulWick.sign z ∈ exactX k I a) hx ?_ ?_ ?_ ?_
  · intro w e;rw [←e];exact g w
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz
  · intro r y hy;rw [map_smul];exact over r hy

open Clifford
def exactC (k I : Type*) [Field k] [Fintype I] [DecidableEq I] (n : ℕ) : Submodule k (Clifford k I) where
  carrier := {x | x.fst ∈ exactX k I n ∧ x.snd ∈ exactX k I n}
  zero_mem' := ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  add_mem' := by intro x y hx hy;exact ⟨Submodule.add_mem _ hx.1 hy.1,Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' := by intro r _ h;exact ⟨Submodule.smul_mem _ r h.1,Submodule.smul_mem _ r h.2⟩

theorem exactC_mul {x y : Clifford k I} (hx : x ∈ exactC k I a) (hy : y ∈ exactC k I b) :
    x*y ∈ exactC k I (a+b) :=
  ⟨Submodule.add_mem _ (exact_mul hx.1 hy.1) (over _ (exact_mul hx.2 (sign_exact hy.2))),
    Submodule.add_mem _ (exact_mul hx.1 hy.2) (exact_mul hx.2 (sign_exact hy.1))⟩

def scaleC (k I : Type*) [Field k] [Fintype I] [DecidableEq I] : Module.End k (Clifford k I) where
  toFun x := pair (scale k I x.fst) (scale k I x.snd)
  map_add' x y := by apply Clifford.ext <;> simp
  map_smul' r x := by
    apply Clifford.ext <;> simp only [fst_smul,snd_smul,fst_pair,snd_pair,RingHom.id_apply] <;>
      exact ((scale k I).toLinearMap.restrictScalars k).map_smul _ _

theorem exactC_independent [CharZero k] : iSupIndep (exactC k I) := by
  refine eigen_independent (scaleC k I) _ (two_inj k) _ ?_
  intro n x hx
  exact Clifford.ext (scale_exact hx.1) (scale_exact hx.2)

theorem exactC_decompose (x : Clifford k I) : x ∈ ⨆ a, exactC k I a := by
  rw [← add_components x]
  apply Submodule.add_mem
  · refine Submodule.iSup_induction (exactX k I)
      (motive:=fun z => liftL z ∈ ⨆ a,exactC k I a) (exact_decompose x.fst) ?_ ?_ ?_
    · intro n u hu;exact (le_iSup (exactC k I) n) ⟨hu,Submodule.zero_mem _⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz
  · refine Submodule.iSup_induction (exactX k I)
      (motive:=fun z => liftR z ∈ ⨆ a,exactC k I a) (exact_decompose x.snd) ?_ ?_ ?_
    · intro n u hu;exact (le_iSup (exactC k I) n) ⟨Submodule.zero_mem _,hu⟩
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz;rw [map_add];exact Submodule.add_mem _ hy hz

def oddLayers (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Layers k (Clifford k I) where
  slice := exactC k I
  split := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top exactC_independent
    (top_unique fun x _ => exactC_decompose x)
  times := exactC_mul

#print axioms exactC_independent
#print axioms oddLayers
end Unary
end HExt
end HigherReconstruction.Characteristic.K
