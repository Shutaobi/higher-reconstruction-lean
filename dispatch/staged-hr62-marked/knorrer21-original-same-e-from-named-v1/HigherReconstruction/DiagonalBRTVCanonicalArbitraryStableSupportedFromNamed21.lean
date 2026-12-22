import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerfOfOrdinary51021
import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31
import HigherReconstruction.DiagonalBRTVCanonicalArbitraryStableRightPaddedQuartet21

/-! The same arbitrary original padded isomorphism e now enters 5734
without supplying any of the four constructed quartets as hypotheses.
The two unpadded quotients are exactly the original coordinate fibres.
The left pad is the literal reflexive coordinate quotient and the
right pad is built from e over exactly that same ring. Bounded
projective lifts are the checked native acyclic-cone lifts, not an
additional external input. Keep the named applications and all four
prescribed Perf presentations explicit. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre BRTV.BoundedCoh BRTV.Hyperbolic
open BRTV.SYStalk.OmegaCup31

variable {k I J R R' : Type} [Field k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing R'] [Algebra k R'] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem canonicalSupportedPerfOfArbitraryStableFromNamed21
    (E : Equation k I R) (F : Equation k J R') {m n : ℕ}
    (e : rings E.F m ≃ₐ[k] rings F.F n)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cwL : CW93PublishedFiniteStatement31 k R)
    (cwR : CW93PublishedFiniteStatement31 k R')
    (cwPad : CW93PublishedFiniteStatement31 k (rings E.F m))
    (stacksL : NativeDepthSingletonExtendStacks090R31 (P k I))
    (stacksR : NativeDepthSingletonExtendStacks090R31 (P k J))
    (stacksPad : NativeDepthSingletonExtendStacks090R31 (P k (Extra I m)))
    (takL : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takR : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1))
    (period : Periodicity k)
    (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left = P₀ ∧ q.right = P₁ := by
  let s : Fibre k R E.F := Fibre.ofEquiv E.coords
  let t : Fibre k R' F.F := Fibre.ofEquiv F.coords
  letI : IsNoetherianRing R := Fibre.noetherian s
  letI : IsNoetherianRing R' := Fibre.noetherian t
  letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
  let a : BRTV.Affine E.F := BRTV.affine E.nz
  let b : BRTV.Affine F.F := BRTV.affine F.nz
  let dL : ℕ := Fintype.card I - 1
  let dR : ℕ := Fintype.card J - 1
  have hcL : Fintype.card I = dL + 1 := BRTV.nonzeroEquationCardPred31 E.sing E.nz
  have hcR : Fintype.card J = dR + 1 := BRTV.nonzeroEquationCardPred31 F.sing F.nz
  let pL : ConstructedProjectiveQuartetInputs31 s :=
    constructedProjectiveQuartetInputsOfStacks090R31 s a dL hcL hDr
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cwL stacksL
  let pR : ConstructedProjectiveQuartetInputs31 t :=
    constructedProjectiveQuartetInputsOfStacks090R31 t b dR hcR hDr
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R') cwR stacksR
  let sPad : Fibre k (rings E.F m) (iterate E.F m) :=
    Fibre.ofEquiv (F := iterate E.F m) (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m)
  let dPad : ℕ := Fintype.card (Extra I m) - 1
  have hnPad : iterate E.F m ≠ 0 := iterate_nz E.nz m
  have hsPad : iterate E.F m ∈
      IsLocalRing.maximalIdeal (FormalDiagonalHessian.P k (Extra I m))^2 := iterate_sq E.sing m
  have hcPad : Fintype.card (Extra I m) = dPad + 1 :=
    BRTV.nonzeroEquationCardPred31 hsPad hnPad
  let pPadL : ConstructedProjectiveQuartetInputs31 sPad :=
    constructedProjectiveQuartetInputsOfStacks090R31 sPad (BRTV.affine hnPad) dPad hcPad hDr
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 (rings E.F m)) cwPad stacksPad
  let pPadR : ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv (F := iterate F.F n) e) :=
    canonicalRightPaddedQuartetOfChosenStableLeft21 E F (m:=m) (n:=n) e pPadL
  obtain ⟨_, hbL⟩ := exists_splitting E.F
    ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) E.sing))
  obtain ⟨_, hbR⟩ := exists_splitting F.F
    ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) F.sing))
  exact Fibre.actualCanonicalKnorrerSupportedPerfOfOrdinary51021 (m:=m) (n:=n)
    s t a b pL pR E.nz F.nz E.sing F.sing hbL hbR stacksL stacksR takL takR
    e pPadL pPadR period P Q P₀ P₁

#print axioms canonicalSupportedPerfOfArbitraryStableFromNamed21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
