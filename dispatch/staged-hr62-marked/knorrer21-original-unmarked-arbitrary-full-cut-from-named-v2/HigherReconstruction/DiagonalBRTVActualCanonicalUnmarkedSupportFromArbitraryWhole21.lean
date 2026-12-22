import HigherReconstruction.DiagonalBRTVActualCanonicalAtClosedPointPublished21
import HigherReconstruction.DiagonalBRTVActualCanonicalSupportOfWholePerf21
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrdinarySupport51021
import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31
import HigherReconstruction.DiagonalBRTVNativeFibreBaseDepthStacks090R31
import HigherReconstruction.KSHull

/-! The literal original (iv) → (i) accepts any given whole-perfect
comparison on the two actual singularity categories. It does not replace
that comparison with one coming from a stable ring isomorphism. All
original Coker and readiness data come from the two original fibres;
the two orders are proved from the original ordinary Takahashi application.
The supported presentations are the frozen intrinsic ones. Nothing
requires the two distinguished residue objects to correspond. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita BoundedCoh
open SYStalk.OmegaCup31
universe u
variable {k I J R R' : Type u} [Field k] [Fintype I] [Fintype J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing R'] [Algebra k R'] [IsLocalRing R']
variable {F : P k I} {G : P k J}
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalUnmarkedSupportFromArbitraryWhole21
    (s : Fibre k R F) (t : Fibre k R' G)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cwL : CW93PublishedFiniteStatement31 k R)
    (cwR : CW93PublishedFiniteStatement31 k R')
    (stacksL : NativeDepthSingletonExtendStacks090R31 (P k I))
    (stacksR : NativeDepthSingletonExtendStacks090R31 (P k J))
    (takL : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takR : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1))
    (p : OnPerfect (T₀).model (S₀).model) :
    Nonempty (OnPerfect (T₀).supported (S₀).supported) := by
  letI : DecidableEq I := Classical.decEq I
  letI : DecidableEq J := Classical.decEq J
  letI : IsNoetherianRing R := s.noetherian
  letI : IsNoetherianRing R' := t.noetherian
  let a : Affine F := affine hF
  let b : Affine G := affine hG
  let dL : ℕ := Fintype.card I - 1
  let dR : ℕ := Fintype.card J - 1
  have hcL : Fintype.card I = dL + 1 := nonzeroEquationCardPred31 sqF hF
  have hcR : Fintype.card J = dR + 1 := nonzeroEquationCardPred31 sqG hG
  let pL : ConstructedProjectiveQuartetInputs31 s :=
    constructedProjectiveQuartetInputsOfStacks090R31 s a dL hcL hDr
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cwL stacksL
  let pR : ConstructedProjectiveQuartetInputs31 t :=
    constructedProjectiveQuartetInputsOfStacks090R31 t b dR hcR hDr
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R') cwR stacksR
  obtain ⟨_,hbL⟩ := exists_splitting F
    ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) sqF))
  obtain ⟨_,hbR⟩ := exists_splitting G
    ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) sqG))
  have orderL : LiteralStandardTakahashiPublished21 k s :=
    literalStandardTakahashi_of_ordinarySupportInverse51021 s a dL hcL
      (actualNativeFibreBaseDepth_of_Stacks090R31 s a dL hcL stacksL) takL
  have orderR : LiteralStandardTakahashiPublished21 k t :=
    literalStandardTakahashi_of_ordinarySupportInverse51021 t b dR hcR
      (actualNativeFibreBaseDepth_of_Stacks090R31 t b dR hcR stacksR) takR
  have cL : Hyperbolic.AtClosedPoint (S₀) :=
    actualCanonicalAtClosedPointOfStandardPublished21 s pL a hF sqF hbL orderL
  have cR : Hyperbolic.AtClosedPoint (T₀) :=
    actualCanonicalAtClosedPointOfStandardPublished21 t pR b hG sqG hbR orderR
  let P₀ := intrinsicPerf (T₀).supported (Hyperbolic.supported_ready hG sqG (pR.orlov31 b))
  let P₁ := intrinsicPerf (S₀).supported (Hyperbolic.supported_ready hF sqF (pL.orlov31 a))
  obtain ⟨q,_,_⟩ := actualCanonicalSupportOfWholePerf21
    t s b a pR pL hG hF sqG sqF cR cL p P₀ P₁
  exact ⟨q⟩

#print axioms actualCanonicalUnmarkedSupportFromArbitraryWhole21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
