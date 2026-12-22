import HigherReconstruction.DiagonalBRTVSelectedCommonCohScalarPerfRead31

/-! Evaluate the same native localized scalar via the actual zero-word functor.
Only the one selected endomorphism type is elaborated in this module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries PointRecovery
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
local notation "C₀" => s.cokernel (point hb)

omit [IsLocalRing R] in
private theorem scalarWord_fromPerf31 {M : Coh R}
    (f : (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨M⟩) :
    (wordImageAfterPerf31 k).map ((selectedCohNative31 R).map f) =
      (wordHZeroChainFunctor31 k (nativePerfectK31 R)).map
        ((OriginalCohCat31.stalkFunctor31 R).map f) :=
  wordImageAfterPerf_map_native31 k (A:=object M) (B:=object M)
    ((OriginalCohCat31.stalkFunctor31 R).map f)

include h in
theorem selectedCommonCoh_nativeScalar_mem_max31 (hF : F ≠ 0)
    (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (wordHZeroChainFunctor31 k (nativePerfectK31 R)).map
        ((OriginalCohCat31.stalkFunctor31 R).map (originalCohScalar31 C₀ r)) =
      (wordHZeroChainFunctor31 k (nativePerfectK31 R)).map
        ((OriginalCohCat31.stalkFunctor31 R).map (originalCohZero31 C₀)) := by
  let X := (selectedCohNative31 R).obj (⟨C₀⟩ : OriginalCohCat31 R)
  have he := congrArg (fun x : X ⟶ X => (wordImageAfterPerf31 k).map x)
    (selectedCommonCoh_nativeScalarPerf_eq_zero31 s h hb hF r hr)
  have hf := scalarWord_fromPerf31 (k:=k) (M:=C₀) (originalCohScalar31 C₀ r)
  have hz := scalarWord_fromPerf31 (k:=k) (M:=C₀) (originalCohZero31 C₀)
  exact hf.symm.trans (he.trans hz)

#print axioms scalarWord_fromPerf31
#print axioms selectedCommonCoh_nativeScalar_mem_max31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
