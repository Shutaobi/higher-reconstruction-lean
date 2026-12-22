import HigherReconstruction.HR67OriginalMarkedCanonicalArrowLayerCoords
import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRawHZero

/-! The inverse coordinate of a single forward label is the actual
original End class of that same P's marked arrow, not a replacement
basis chosen in the radical quotient. -/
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

theorem canonicalChosenRaw_arrowLayerCoords_inverse_original (j : P.J) :
    ((canonicalChosenRaw_arrowLayerCoords a res P).symm (Pi.single j (1 : k))).val =
      Ideal.Quotient.mkₐ k ((radical (Module.End R (R × M)))^2)
        (P.α ((boundariesZero P.E).mkQ (degreeProjection 0
          (Literal.atom (q:=PCDual.GZ.gamma P.q) (P.q.src j) [PCDual.GZ.original j])))) := by
  letI := residueFinite res
  letI := P.fin
  let F := canonicalChosenRaw a res P
  let E := originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal
    P.reverse_rule P.time_rule F
  let A := Module.End R (R × M)
  let π : A →ₐ[k] OriginalEndRadicalSquareJet R M := Ideal.Quotient.mkₐ k ((radical A)^2)
  let x : ZeroArray k (PCDual.GZ.gamma P.q) := degreeProjection 0
    (Literal.atom (q:=PCDual.GZ.gamma P.q) (P.q.src j) [PCDual.GZ.original j])
  let u : A := originalRawChosenZeroArrayValue P.E F x
  let v : A := P.α ((boundariesZero P.E).mkQ x)
  have huv : u = v := canonicalChosenRaw_hZero a res P ((boundariesZero P.E).mkQ x)
  have hc : (E (π u) : JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1) =
      JetQuotient.cut (pathLength (q:=PCDual.GZ.gamma P.q)) 1 x :=
    (originalRawChosenFirstLengthQuotientEquiv_mk D P.E P.W P.normal
      P.reverse_rule P.time_rule F u).trans
      (originalRawChosenFirstLengthCut_value P.E P.W P.normal P.reverse_rule P.time_rule F x)
  change ((canonicalChosenRaw_arrowLayerCoords a res P).symm (Pi.single j (1 : k))).val = π v
  rw [canonicalChosenRaw_arrowLayerCoords_inverse a res P]
  apply E.injective
  change E (E.symm (originalNativeShortArrowFill P.q (Pi.single j (1 : k)))) = E (π v)
  rw [AlgEquiv.apply_symm_apply]
  calc
    _ = (Pi.single (originalNativeShortForward P.q j) (1 : k) :
      JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1) :=
        originalNativeShortArrowFill_single P.q j
    _ = JetQuotient.cut (pathLength (q:=PCDual.GZ.gamma P.q)) 1 x :=
        (originalNativeShortForward_cut_atom P.q j).symm
    _ = E (π u) := hc.symm
    _ = E (π v) := congrArg (fun z : A => E (π z)) huv

#print axioms canonicalChosenRaw_arrowLayerCoords_inverse_original
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
