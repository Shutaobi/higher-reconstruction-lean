import HigherReconstruction.HHBarCharPolyQuasi

/-! A termwise split of the actual polynomial reduced/full comparison.
The splitting is the polynomial extension of a linear splitting of
the original coefficient spaces. It is not asserted to be a chain map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction CompletedMixedCoordinates
  CorrectedCycleLifts CompletedDiagonalCliffordMap CompletedDiagonalSymbol CompletedDiagonalEquiv
  EndDiagonalTwoSymbols CorrectedLiftProduct KoszulExteriorCone FormalCoordinateErasure
  FormalSeriesPartial DiagonalRegularCoefficients Polys

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem includeP_term_leftInverse31 (M : Omission T b) (i j : Bool) (n : ℤ) :
    ∃ l : (M.fullP i j).X n →ₗ[_root_.Polynomial k] (M.reducedP i j).X n,
      l.comp ((M.includeP i j).app n) = LinearMap.id := by
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let a : space k T n →ₗ[k] space k (∅ : Finset I) n :=
    Submodule.inclusion (fun _ h => good_mono (Finset.empty_subset T) h)
  have ak : LinearMap.ker a = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (congrArg (fun y : space k (∅ : Finset I) n => y.val)
      (LinearMap.mem_ker.mp hx))
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective (K := k)
    (V := ↥(space k T n)) (V' := ↥(space k (∅ : Finset I) n)) a ak
  let er := identify k T n
  let ef := identify k (∅ : Finset I) n
  refine ⟨er.toLinearMap.comp ((PolynomialModule.map k s).comp ef.symm.toLinearMap), ?_⟩
  apply LinearMap.ext
  intro x
  let z := er.symm x
  have hz : er z = x := er.apply_symm_apply x
  have hx : (M.includeP i j).app n x = ef (PolynomialModule.map k a z) := by
    apply Subtype.ext
    funext t
    calc
      _ = x.val t := rfl
      _ = (PolynomialModule.eval t z).val :=
        (congrArg (fun y : polySpace k T n => y.val t) hz).symm
      _ = _ := (congrArg (fun y : space k (∅ : Finset I) n => y.val)
        (PolynomialModule.eval_map k a z t)).symm
  change er (PolynomialModule.map k s (ef.symm ((M.includeP i j).app n x))) = x
  rw [hx, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext t
  change (PolynomialModule.eval t (PolynomialModule.map k s (PolynomialModule.map k a z))).val =
    x.val t
  rw [PolynomialModule.eval_map, PolynomialModule.eval_map]
  have hsz : s (a (PolynomialModule.eval t z)) = PolynomialModule.eval t z :=
    LinearMap.congr_fun hs _
  exact (congrArg (fun y : space k T n => y.val) hsz).trans
    (congrArg (fun y : polySpace k T n => y.val t) hz)

#print axioms includeP_term_leftInverse31
end HigherReconstruction.Characteristic.K.Axis.Omission
