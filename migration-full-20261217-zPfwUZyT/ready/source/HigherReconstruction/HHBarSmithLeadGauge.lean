import HigherReconstruction.HHBarSmithLeadLeading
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
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! Smith Prop. 3.5 gives an even conjugating unit i whose leading term
is id. We only use the effect of i on residue words; that i⁻¹ fixes the
vacuum and that (19) holds are consequences, not assumptions. -/
open KoszulModel (Direct Plain)
open KoszulModel.SmithPi (project reduce E₀)
namespace Graph
variable {T : Palette k I} {b : I → MvPowerSeries I k} {μ : List T.S → Letters k T.S}

def Corrects (T : Palette k I) (c : (Plain k I)ˣ) : Prop :=
  ∀ i : T.S, reduce k I c.val (Palette.down k I i.val) - Palette.down k I i.val ∈
    Palette.below k I (T.size i)

variable {c : (Plain k I)ˣ}
theorem Corrects.one (h : Corrects T c) : reduce k I c.val 1 = 1 := by
  have e := h T.u
  have a : Palette.down k I T.u.val = 1 :=
    (T.evaluation_single _).symm.trans T.evaluation_unit
  rw [a,T.size_unit,T.below_decode] at e
  apply sub_eq_zero.mp
  apply T.evaluation.symm.injective
  rw [map_zero]
  exact Finsupp.ext fun i => e i (Nat.zero_le _)

theorem Corrects.inv_one (h : Corrects T c) : reduce k I (c⁻¹).val 1 = 1 := by
  have f := congrArg (reduce k I (c⁻¹).val) h.one
  rw [← Module.End.mul_apply,← map_mul,Units.inv_mul,map_one (reduce k I)] at f
  exact f.symm

def Conjugated (c : (Plain k I)ˣ) (A B : List T.S → Plain k I) : Prop :=
  ∀ w, w ≠ [] → B w = c.val * A w * (c⁻¹).val

theorem Corrects.vacuum {A B : List T.S → Plain k I} (h : Corrects T c)
    (e : Conjugated (T:=T) c A B) (w : List T.S) (hw : w ≠ []) :
    reduce k I (B w) 1 = reduce k I c.val (reduce k I (A w) 1) := by
  rw [e w hw,map_mul,map_mul,Module.End.mul_apply,h.inv_one]
  rfl

def Origin (T : Palette k I) (μ : List T.S → Letters k T.S)
    (A : List T.S → Plain k I) : Prop :=
  ∀ w, w ≠ [] → ∀ j : T.S,
    reduce k I (A w) (Palette.down k I j.val) =
      T.encode (koszulSign k (T.g j + 1) • μ (w ++ [j]))

theorem Origin.vacuum {A : List T.S → Plain k I} (r : Origin T μ A)
    (p : T.RightMinimal μ) (i : T.S) :
    reduce k I (A [i]) 1 = Palette.down k I i.val := by
  have e := r [i] (by simp) T.u
  have a : Palette.down k I T.u.val = 1 :=
    (T.evaluation_single _).symm.trans T.evaluation_unit
  rw [a,List.cons_append,List.nil_append,p.pair,T.times_last,T.encode_single,one_smul] at e
  exact e

theorem Corrects.leading {A : List T.S → Plain k I} (h : Corrects T c)
    (p : T.RightMinimal μ) (r : Origin T μ A) (u : Direct b T.g μ)
    (e : Conjugated (T:=T) c A u.F) : Leading u := by
  intro i
  rw [h.vacuum e [i] (by simp),r.vacuum p i]
  exact h i

end Graph
#print axioms Graph.Corrects.one
#print axioms Graph.Corrects.inv_one
#print axioms Graph.Corrects.vacuum
#print axioms Graph.Origin.vacuum
#print axioms Graph.Corrects.leading
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
