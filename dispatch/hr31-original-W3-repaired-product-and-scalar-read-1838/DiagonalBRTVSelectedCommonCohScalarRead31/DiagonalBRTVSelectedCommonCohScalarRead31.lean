import HigherReconstruction.DiagonalBRTVSelectedCommonCohScalars31

/-!
Read the selected R-scalar endomorphisms in both actual destinations of
the same ordinary localization. The native map is the original native
stalk chain and zero word. The old side uses exactly its given ordinary
projection. This is not a dg comparison between the destinations.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery BoundedQuotient
open SYStalk.StalkBounded (object)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
local notation "α" => selectedCohAlpha31 s h hb
local notation "C₀" => s.cokernel (point hb)

theorem selectedCommonCoh_nativeOrdinaryWord31 (hF : F ≠ 0) {M N : Coh R}
    (f : (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩) :
    (wordImageAfterPerf31 k).map
      ((selectedCohCommonToNative31 s h hb hF).map ((oneExactQ31 α).map f)) =
      wordHZeroChain31 k (nativePerfectK31 R) (A:=object M) (B:=object N)
        ((OriginalCohCat31.stalkFunctor31 R).map f) :=
  (congrArg (fun t => (wordImageAfterPerf31 k).map t)
    (oneExactLift_map31 α (selectedCohNative31 R) (selectedCohNative_inverts31 s h hb hF) f)).trans
    (wordImageAfterPerf_map_native31 k (A:=object M) (B:=object N) ((OriginalCohCat31.stalkFunctor31 R).map f))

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
  have e := congrArg (fun x => (selectedCohCommonToOriginal31 s h hb S pv params hF).map x)
    (selectedCohCommon_scalar_mem_max31 s h hb r hr)
  have ef := selectedCommonCoh_originalOrdinaryMap31 s h hb S pv params hF (originalCohScalar31 C₀ r)
  have ez := selectedCommonCoh_originalOrdinaryMap31 s h hb S pv params hF
    (originalCohZero31 C₀)
  exact ef.symm.trans (e.trans (ez.trans (map_zero _)))

include h in
theorem selectedCommonCoh_nativeScalar_mem_max31 (hF : F ≠ 0)
    (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    wordHZeroChain31 k (nativePerfectK31 R) (A:=object C₀) (B:=object C₀)
        ((OriginalCohCat31.stalkFunctor31 R).map (originalCohScalar31 C₀ r)) =
      wordHZeroChain31 k (nativePerfectK31 R) (A:=object C₀) (B:=object C₀)
        ((OriginalCohCat31.stalkFunctor31 R).map (originalCohZero31 C₀)) := by
  have e := congrArg
    (fun x => (wordImageAfterPerf31 k).map ((selectedCohCommonToNative31 s h hb hF).map x))
    (selectedCohCommon_scalar_mem_max31 s h hb r hr)
  have ef := selectedCommonCoh_nativeOrdinaryWord31 s h hb hF (originalCohScalar31 C₀ r)
  have ez := selectedCommonCoh_nativeOrdinaryWord31 s h hb hF
    (originalCohZero31 C₀)
  exact ef.symm.trans (e.trans ez)

#print axioms selectedCommonCoh_nativeOrdinaryWord31
#print axioms selectedCommonCoh_originalOrdinaryMap31
#print axioms selectedCommonCoh_originalScalar_mem_max31
#print axioms selectedCommonCoh_nativeScalar_mem_max31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
