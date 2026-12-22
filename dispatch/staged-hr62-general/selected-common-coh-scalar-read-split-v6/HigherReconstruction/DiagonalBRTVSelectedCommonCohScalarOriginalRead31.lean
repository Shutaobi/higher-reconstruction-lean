import HigherReconstruction.DiagonalBRTVSelectedCommonCohScalars31

/-! The original H⁰ projection's scalar read, separated from native Word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries PointRecovery
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
local notation "α" => selectedCohAlpha31 s h hb
local notation "C₀" => s.cokernel (point hb)

theorem selectedCommonCoh_originalOrdinaryMap31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) {M N : Coh R}
    (f : (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩) :
    (selectedCohCommonToOriginal31 s h hb S pv params hF).map ((oneExactQ31 α).map f) =
      S.coh.fromMap (M:=M) (N:=N) f :=
  oneExactLift_map31 α (OriginalCohCat31.projectionFunctor31 S)
    (selectedCohOriginal_inverts31 s h hb S pv params hF) f

include h in
theorem selectedCommonCoh_originalScalar_mem_max31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0)
    (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    S.coh.fromMap (M:=C₀) (N:=C₀) (originalCohScalar31 C₀ r) = 0 := by
  let Q := oneExactQ31 α
  let G := selectedCohCommonToOriginal31 s h hb S pv params hF
  let X := Q.obj (⟨C₀⟩ : OriginalCohCat31 R)
  have e := congrArg (fun x : X ⟶ X => G.map x) (selectedCohCommon_scalar_mem_max31 s h hb r hr)
  have ef := selectedCommonCoh_originalOrdinaryMap31 s h hb S pv params hF
    (M:=C₀) (N:=C₀) (originalCohScalar31 C₀ r)
  have ez := selectedCommonCoh_originalOrdinaryMap31 s h hb S pv params hF
    (M:=C₀) (N:=C₀) (originalCohZero31 C₀)
  have e0 : S.coh.fromMap (M:=C₀) (N:=C₀) (originalCohZero31 C₀) =
      (0 : S.model.dg.Hom (S.coh.atModule C₀) (S.coh.atModule C₀) 0) :=
    map_zero (S.coh.fromMap (M:=C₀) (N:=C₀))
  exact (ef.symm.trans (e.trans ez)).trans e0

#print axioms selectedCommonCoh_originalOrdinaryMap31
#print axioms selectedCommonCoh_originalScalar_mem_max31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
