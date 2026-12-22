import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRawHZero
import HigherReconstruction.HR67OriginalRawChosenZeroArrayValue
import HigherReconstruction.HR67OriginalEndFirstArrowLayer
import HigherReconstruction.HR67GZOriginalLengthOneVertex

/-! Read a genuine native forward generator through the same canonical
pre-deletion Raw map, first in the original End and then in its radical
square quotient. No first-coordinate inverse is used in the proof. -/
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

theorem canonicalChosenRaw_forwardPCValue (j : P.J) :
    letI := residueFinite res
    (Canonical.presentation R ((Standard.C R M).data k)).E.symm
      ((canonicalChosenRaw a res P).f.f (nativeOriginalLengthOne (k:=k) P.q j)) =
      P.α ((boundariesZero P.E).mkQ (degreeProjection 0
        (Literal.atom (q:=PCDual.GZ.gamma P.q) (P.q.src j) [PCDual.GZ.original j]))) := by
  letI := residueFinite res
  let F := canonicalChosenRaw a res P
  let L := (chart (k:=k) (q:=PCDual.GZ.gamma P.q)).values
  let w := Literal.atom (k:=k) (q:=PCDual.GZ.gamma P.q) (P.q.src j) [PCDual.GZ.original j]
  let x : ZeroArray k (PCDual.GZ.gamma P.q) := degreeProjection 0 w
  let g := (Canonical.presentation R ((Standard.C R M).data k)).E.symm.toLinearMap.comp F.f.f
  have hw : homogeneous 0 w := atom_grade (q:=PCDual.GZ.gamma P.q) (P.q.src j) [PCDual.GZ.original j]
  have hrep : L.symm (extendLinear 0 x) = nativeOriginalLengthOne (k:=k) P.q j := by
    change L.symm (extendLinear 0 (degreeProjection 0 w)) = L.symm w
    exact congrArg L.symm (extend_project 0 hw)
  change g (nativeOriginalLengthOne (k:=k) P.q j) = P.α ((boundariesZero P.E).mkQ x)
  calc
    _ = g (L.symm (extendLinear 0 x)) := congrArg g hrep.symm
    _ = originalRawChosenZeroArrayValue P.E F x := (originalRawChosenZeroArrayValue_read P.E F x).symm
    _ = _ := canonicalChosenRaw_hZero a res P ((boundariesZero P.E).mkQ x)

theorem canonicalChosenRaw_forwardSquareValue (j : P.J) :
    letI := residueFinite res
    let A := Module.End R (R × M)
    let q₂ : A →ₐ[k] OriginalEndRadicalSquareJet R M := Ideal.Quotient.mkₐ k ((radical A)^2)
    q₂ ((Canonical.presentation R ((Standard.C R M).data k)).E.symm
      ((canonicalChosenRaw a res P).f.f (nativeOriginalLengthOne (k:=k) P.q j))) =
      q₂ (P.α ((boundariesZero P.E).mkQ (degreeProjection 0
        (Literal.atom (q:=PCDual.GZ.gamma P.q) (P.q.src j) [PCDual.GZ.original j])))) := by
  letI := residueFinite res
  let A := Module.End R (R × M)
  let q₂ : A →ₐ[k] OriginalEndRadicalSquareJet R M := Ideal.Quotient.mkₐ k ((radical A)^2)
  exact congrArg (fun y : A => q₂ y) (canonicalChosenRaw_forwardPCValue a res P j)

#print axioms canonicalChosenRaw_forwardPCValue
#print axioms canonicalChosenRaw_forwardSquareValue
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
