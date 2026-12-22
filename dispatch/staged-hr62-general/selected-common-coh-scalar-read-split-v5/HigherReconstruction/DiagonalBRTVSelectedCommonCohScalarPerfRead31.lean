import HigherReconstruction.DiagonalBRTVSelectedCommonCohScalars31

/-! A typed map equality in the actual second localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries PointRecovery
open BoundedCoh BoundedQuotient
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
local notation "α" => selectedCohAlpha31 s h hb
local notation "C₀" => s.cokernel (point hb)

theorem selectedCommonCoh_nativeOrdinaryPerf31 (hF : F ≠ 0) {M N : Coh R}
    (f : (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩) :
    (selectedCohCommonToNative31 s h hb hF).map ((oneExactQ31 α).map f) =
      (selectedCohNative31 R).map f :=
  oneExactLift_map31 α (selectedCohNative31 R) (selectedCohNative_inverts31 s h hb hF) f

include h in
theorem selectedCommonCoh_nativeScalarPerf_eq_zero31 (hF : F ≠ 0)
    (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (selectedCohNative31 R).map (originalCohScalar31 C₀ r) =
      (selectedCohNative31 R).map (originalCohZero31 C₀) := by
  let Q := oneExactQ31 α
  let G := selectedCohCommonToNative31 s h hb hF
  let X := Q.obj (⟨C₀⟩ : OriginalCohCat31 R)
  have e := congrArg (fun x : X ⟶ X => G.map x) (selectedCohCommon_scalar_mem_max31 s h hb r hr)
  have ef := selectedCommonCoh_nativeOrdinaryPerf31 s h hb hF
    (M:=C₀) (N:=C₀) (originalCohScalar31 C₀ r)
  have ez := selectedCommonCoh_nativeOrdinaryPerf31 s h hb hF
    (M:=C₀) (N:=C₀) (originalCohZero31 C₀)
  exact ef.symm.trans (e.trans ez)

#print axioms selectedCommonCoh_nativeOrdinaryPerf31
#print axioms selectedCommonCoh_nativeScalarPerf_eq_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
