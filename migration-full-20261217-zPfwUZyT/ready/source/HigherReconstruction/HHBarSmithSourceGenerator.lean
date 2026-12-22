import HigherReconstruction.HHBarSmithTailFormula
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

/-! Smith Lemma 3.4 is exact for the graph-side wedge binary.
The sign of the unsuspended rightmost argument converts right
multiplication by a generator to ordinary left creation. -/
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open KoszulModel.AxisSwap (Wg)
namespace Tail
variable (T : Palette k I) {μ : List T.S → Letters k T.S}

theorem cross_word (v : List I) (i : I) :
    koszulSign k (v.length:ℤ) • (wedge k v * theta k i) = theta k i * wedge k v := by
  induction v with
  | nil =>
    change koszulSign k 0 • (1 * theta k i) = theta k i * 1
    rw [sign_zero,one_smul,mul_one,one_mul]
  | cons j v ih =>
    have e : theta k j * theta k i = -(theta k i * theta k j) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [wedge_cons,List.length_cons,Nat.cast_succ,← neg_sign,neg_smul,mul_assoc,
      ← mul_smul_comm,ih,← mul_assoc,e,neg_mul,neg_neg,mul_assoc]

theorem crossing (a : T.S) (i : I) :
    koszulSign k (T.g a+1) •
      (Palette.down k I a.val * Palette.down k I (theta k i)) =
        Wg k i (Palette.down k I a.val) := by
  have p := congrArg (Palette.down k I) (cross_word (k:=k) (T.repr a) i)
  rw [T.word_eq,map_smul] at p
  have e : T.g a + 1 = ((T.repr a).length:ℤ) := by rw [Palette.g,sub_add_cancel]; rfl
  have d (x y : Exterior k I) :
      Palette.down k I (x*y) = Palette.down k I x * Palette.down k I y :=
    map_mul (extChange (LaurentEvaluateOne.evalOne k).toRingHom I) _ _
  have g : Palette.down k I (theta k i) = ExteriorAlgebra.ι k (Pi.single i 1 : I → k) := by
    change extChange (LaurentEvaluateOne.evalOne k).toRingHom I (theta k i) = _
    rw [theta,ext_generators]
    congr 1
    funext j
    rw [Pi.single_apply,Pi.single_apply]
    split <;> simp
  rw [d,d] at p
  rw [e,p,g,Wg,wedge_apply]

theorem first_signed (h : T.RightMinimal μ) (i : I) (a : T.S) :
    tensor T μ [] 1 (fun _ => i) (Palette.down k I a.val) =
      -(Wg k i (Palette.down k I a.val)) := by
  have e := h.pair a (T.gen i)
  rw [T.gen_degree,zero_add,sign_one,neg_one_smul] at e
  have g : μ [a,T.gen i] = -T.times a (T.gen i) := neg_eq_iff_eq_neg.mp e
  rw [tensor,operator_on,T.gen_inputs]
  have p : List.ofFn (fun _ : Fin 1 => i) = [i] := by simp [List.ofFn_succ]
  rw [p,List.map_singleton,List.nil_append,← BarTriangular.word_append,taylor_word]
  change T.encode (koszulSign k (T.g a+1) • μ [a,T.gen i]) = _
  have t : T.encode (T.times a (T.gen i)) =
      Palette.down k I a.val * Palette.down k I (theta k i) := T.evaluation_times _ _
  rw [g,smul_neg,map_neg,map_smul,t,Tail.crossing T]

theorem first_tensor (h : T.RightMinimal μ) (i : I) :
    tensor T μ [] 1 (fun _ => i) = -Wg k i := by
  have e : (tensor T μ [] 1 (fun _ => i)).comp T.encode = (-Wg k i).comp T.encode := by
    apply Finsupp.lhom_ext
    intro j r
    rw [LinearMap.comp_apply,LinearMap.comp_apply,T.encode_single,map_smul,map_smul,
      first_signed T h]
    rfl
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := T.evaluation.surjective x
  exact LinearMap.congr_fun e y

end Tail

#print axioms Tail.cross_word
#print axioms Tail.first_tensor
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
