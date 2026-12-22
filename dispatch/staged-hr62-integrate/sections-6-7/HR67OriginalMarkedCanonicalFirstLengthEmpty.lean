import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRaw
import HigherReconstruction.HR67OriginalRawChosenFirstLengthQuotientEquiv
import HigherReconstruction.HR67GZOriginalNativeShortSpan

/-! The first quotient of the very same canonical original Raw arrow
has empty coordinates equal to the actual End augmentation. In
particular its positive first layer is the literal marked radical layer;
this is before any deletion or change of the chosen normalized model. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

theorem canonicalChosenRaw_firstLengthEmpty (z : OriginalEndRadicalSquareJet R M) (i : Option Unit) :
    letI := residueFinite res
    letI := P.fin
    (originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal
      P.reverse_rule P.time_rule (canonicalChosenRaw a res P) z :
      JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1)
        (originalNativeShortEmpty P.q i) = D.radicalSquareRead z i := by
  letI := residueFinite res
  letI := P.fin
  let F := canonicalChosenRaw a res P
  let A := Module.End R (R × M)
  let j : A →ₐ[k] OriginalEndRadicalSquareJet R M := Ideal.Quotient.mkₐ k ((radical A)^2)
  let e := originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal P.reverse_rule P.time_rule F
  let p := originalNativeShortEmpty P.q i
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective k ((radical A)^2) z
  obtain ⟨x, hx⟩ := originalRawChosenZeroArrayValue_surjective P.E F r
  let v : A := originalRawChosenZeroArrayValue P.E F x
  have hz : j v = z := (congrArg (fun w : A => j w) hx).trans hr
  have hc : (e (j v) : JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1) =
      JetQuotient.cut (pathLength (q:=PCDual.GZ.gamma P.q)) 1 x :=
    (originalRawChosenFirstLengthQuotientEquiv_mk D P.E P.W P.normal
      P.reverse_rule P.time_rule F v).trans
      (originalRawChosenFirstLengthCut_value P.E P.W P.normal P.reverse_rule P.time_rule F x)
  let read : OriginalEndRadicalSquareJet R M → k := fun w =>
    (e w : JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1) p
  change read z = D.radicalSquareRead z i
  calc
    _ = read (j v) := congrArg read hz.symm
    _ = originalNativeZeroAugment x i := congrFun hc p
    _ = D.π v i := congrFun (originalRawChosenZeroArrayValue_augment_fromPCEmpty D P.E F x).symm i
    _ = D.radicalSquareRead (j v) i := congrFun (D.radicalSquareRead_mk v).symm i
    _ = _ := congrArg (fun w : OriginalEndRadicalSquareJet R M => D.radicalSquareRead w i) hz

theorem canonicalChosenRaw_firstLengthArrowKernel (z : OriginalEndRadicalSquareJet R M) :
    letI := residueFinite res
    letI := P.fin
    z ∈ D.originalArrowLayer ↔ ∀ i : Option Unit,
      (originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal
        P.reverse_rule P.time_rule (canonicalChosenRaw a res P) z :
        JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1)
          (originalNativeShortEmpty P.q i) = 0 := by
  letI := residueFinite res
  letI := P.fin
  change D.radicalSquareRead z = 0 ↔ _
  constructor
  · intro h i
    exact (canonicalChosenRaw_firstLengthEmpty a res P z i).trans (congrFun h i)
  · intro h
    funext i
    exact (canonicalChosenRaw_firstLengthEmpty a res P z i).symm.trans (h i)

#print axioms canonicalChosenRaw_firstLengthEmpty
#print axioms canonicalChosenRaw_firstLengthArrowKernel
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
