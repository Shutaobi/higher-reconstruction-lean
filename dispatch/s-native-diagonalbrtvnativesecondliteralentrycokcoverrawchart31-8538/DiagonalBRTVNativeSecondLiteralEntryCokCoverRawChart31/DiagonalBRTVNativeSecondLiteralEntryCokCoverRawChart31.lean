import HigherReconstruction.DiagonalBRTVNativeMCMStalkCoverOfStacks090R31
import HigherReconstruction.DiagonalBRTVNativeStalkLinearEquivIso31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31

/-! Essential coverage of the literal entry objects in the same
native second localization. The raw chart determines its own
d=card I-1, and the endpoint is oriented from the entry to X. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I]
  [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I}

theorem actualNativeSecondLiteralEntryCokCover_of_rawStacks090R31
    (e : R ≃ₐ[k] Hyp F) (order : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2) (nz : F ≠ 0)
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I)) (X : SecondDerived31 R) :
    ∃ Q : Z2.Label F, Nonempty
      (((qAc R) ⋙ qPerf31 R).obj (object ((Fibre.ofEquiv e).entryCok Q.down)) ≅ X) := by
  let s : Fibre k R F := Fibre.ofEquiv e
  let af : Affine F := BRTV.affine nz
  let d := Fintype.card I - 1
  have hcard : Fintype.card I = d + 1 := BRTV.nonzeroEquationCardPred31 order nz
  have hc : SecondDerivedMCMStalkCover31 R d :=
    actualNativeSecondDerivedMCMStalkCover_of_Stacks090R31 s af d hcard hStacks
  obtain ⟨M, T, ⟨h⟩⟩ :=
    secondDerivedPresentedStalkCover_of_mcmDepth31 k s af d hcard hc X
  obtain ⟨Q, ⟨u⟩⟩ := actualEntryCokOfAmbientPresentation31 s M T
  let G : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let v : object (s.entryCok Q.down) ≅ object M := actualNativeStalkLinearEquivIso31 u
  exact ⟨Q, ⟨G.mapIso v ≪≫ h.symm⟩⟩

#print axioms actualNativeSecondLiteralEntryCokCover_of_rawStacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
