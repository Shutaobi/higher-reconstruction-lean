import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31
import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerf21
import HigherReconstruction.DiagonalSelectedTwIntrinsic
import HigherReconstruction.KSHull

/-! One-sided padding can take the original, unpadded endpoint as its common singular
model. The old MCM cover and singular-Yoneda comparison already live over that ring.
Only the fibre-dependent perfect-quotient and Coker calculations are redone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31 PointRecovery.Morita
open SYStalk.OmegaCup31 Hyperbolic
open ResidueDual.Node.Chart (Equation)

/-- Change the presentation, not the base ring or its reference singular model.
In particular, no Stacks depth lemma or CW comparison is requested a second time. -/
private def quartetOnSameOriginalEndpoint21
    {k I J R : Type} [Field k] [Fintype I] [Fintype J] [CommRing R]
    [IsLocalRing R] [_root_.Algebra k R] {f : P k I} {g : P k J}
    {s : Fibre k R f} (v : ConstructedProjectiveQuartetInputs31 s)
    (t : Fibre k R g) (ag : Affine g) (num : Fintype.card J = Fintype.card I) :
    ConstructedProjectiveQuartetInputs31 t := by
  let Q := nativeAllKoszulConstructedPerfect31 t
  have liftOn : NativeBoundedProjectiveQAcHomOnto31 R :=
    nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31 v.lifting
  have hp : NativeAllKoszulPublishedPerfectOnly31 t Q :=
    nativeAllKoszulConstructedPerfectOnly_of_exactRepresentedImage31 t
      (actualKoszulCohsConstructedFirstLiteral31 g) ag
      (actualKoszulCohsConstructedFirstLiteral_isLocalization31 g v.drinfeld)
      (nativeAllKoszulLiftHZeroToFirst_isLocalization31 g) v.drinfeld liftOn
  exact { Q := Q, drinfeld := v.drinfeld, lifting := v.lifting,
          allPerfect := nativeAllKoszulPublishedVerdier_of_perfect31 t Q hp,
          cw := v.cw, d := v.d, cardEq := num.trans v.cardEq, cover := v.cover,
          onto := secondDerivedEntryCokMapsOnto_of_literalStacks0649_31 k t ag v.lifting }

variable {k I J R R' : Type} [Field k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']

/-- The given isomorphism ends in the unpadded chart of the right original
ring. Its inverse and that very chart present the left padded potential on R'. -/
private def oneSidedEndsInOriginalRing21
    (E : Equation k I R) (F : Equation k J R') (m : ℕ)
    (e : rings E.F m ≃ₐ[k] rings F.F 0)
    (p : ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv (F:=E.F) E.coords))
    (q : ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv (F:=F.F) F.coords))
    (K : Periodicity k) :
    OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=R')).model := by
  have num : Fintype.card (Extra I m) = Fintype.card J := by
    rw [extra_card]
    simpa only [Nat.mul_zero,Nat.add_zero] using E.ring_balance F (m:=m) (n:=0) e
  let t := Fibre.ofEquiv (F:=iterate E.F m) (F.coords.trans e.symm)
  let ag := affine (iterate_nz E.nz m)
  let v := quartetOnSameOriginalEndpoint21 q t ag num
  let a := p.orlov31 (affine E.nz)
  let b := q.orlov31 (affine F.nz)
  let r := (a.forward (affine E.nz)).trans
    ((tower K E.nz E.sing m).trans ((v.orlov31 ag).forward ag).symm)
  exact r.onPerfect (singular_ready E.nz E.sing a)
    (intrinsicPerf _ (singular_ready E.nz E.sing a))
    (intrinsicPerf _ (singular_ready F.nz F.sing b))

/-- The printed (iii) implies the actual unmarked (iv) using only the two
original geometric inputs; no third CW statement, no padded ambient depth
schema, and no identification of the residue objects are hypotheses. -/
theorem originalGivenOneSidedIsoToCanonicalWholeWithoutPaddedInputs21
    (E : Equation k I R) (F : Equation k J R') {m n : ℕ}
    (hz : min m n = 0) (e : rings E.F m ≃ₐ[k] rings F.F n)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cwE : CW93PublishedFiniteStatement31 k R) (cwF : CW93PublishedFiniteStatement31 k R')
    (stE : NativeDepthSingletonExtendStacks090R31 (P k I))
    (stF : NativeDepthSingletonExtendStacks090R31 (P k J)) (K : Periodicity k) :
    Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=R')).model) := by
  let s := Fibre.ofEquiv (F:=E.F) E.coords
  let t := Fibre.ofEquiv (F:=F.F) F.coords
  letI : IsNoetherianRing R := s.noetherian
  letI : IsNoetherianRing R' := t.noetherian
  let p := constructedProjectiveQuartetInputsOfStacks090R31 s (affine E.nz) (Fintype.card I - 1)
    (nonzeroEquationCardPred31 E.sing E.nz) hDr (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cwE stE
  let q := constructedProjectiveQuartetInputsOfStacks090R31 t (affine F.nz) (Fintype.card J - 1)
    (nonzeroEquationCardPred31 F.sing F.nz) hDr (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R') cwF stF
  rcases le_total m n with h | h
  · have h0 : m = 0 := (min_eq_left h).symm.trans hz
    subst m
    let z := oneSidedEndsInOriginalRing21 F E n e.symm q p K
    exact ⟨⟨z.right,z.left,z.equiv.symm⟩⟩
  · have h0 : n = 0 := (min_eq_right h).symm.trans hz
    subst n
    exact ⟨oneSidedEndsInOriginalRing21 E F m e p q K⟩

#print axioms originalGivenOneSidedIsoToCanonicalWholeWithoutPaddedInputs21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
