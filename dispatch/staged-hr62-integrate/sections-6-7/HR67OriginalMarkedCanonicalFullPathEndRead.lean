import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRaw
import HigherReconstruction.HR67OriginalRawFullPathEndHom

/-! Read the already constructed canonical Raw arrow on every complete
coefficient array, through its original End coefficient chart. No new
map into the quotient, or alternate representative of α, is chosen. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput

variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

theorem canonicalChosenRaw_fullPathEnd_read (x : (PCDual.GZ.gamma P.q).Path → k) :
    letI := residueFinite res
    originalRawFullPathEndHom P.E (canonicalChosenRaw a res P) x =
      P.α ((boundariesZero P.E).mkQ (degreeProjection 0 x)) := by
  letI := residueFinite res
  let X := (Standard.C R M).data k
  let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  have hm : v none = X.e ∧ (∑ i, v i) = 1 := canonicalChosenRaw_free_total a D
  let L := (chart (k:=k) (q:=PCDual.GZ.gamma P.q)).values
  let z := L.symm x
  let C := canonicalHZeroCoefficientArrow_chain (e:=none) R X P.E
    v P.α P.cont P.marked hm.1 hm.2
  have hf : (canonicalChosenRaw a res P).f.f z = C.f z := rfl
  change (Canonical.presentation R X).E.symm ((canonicalChosenRaw a res P).f.f z) = _
  calc
    _ = (Canonical.presentation R X).E.symm (C.f z) :=
      congrArg (Canonical.presentation R X).E.symm hf
    _ = (OriginalArrow.ofActualHZero R P.E v P.α P.cont P.marked).f
        (restrictZero (chart.values z)) := by
      change (Canonical.presentation R X).E.symm
          ((canonicalHZeroCoefficientArrow_chain (e:=none) R X P.E v P.α P.cont P.marked hm.1 hm.2).f z) = _
      rw [canonicalHZeroCoefficientArrow_chain_read, LinearEquiv.symm_apply_apply]
    _ = P.α ((boundariesZero P.E).mkQ (degreeProjection 0 (chart.values z))) :=
      OriginalArrow.ofActualHZero_reads R P.E v P.α P.cont P.marked (chart.values z)
    _ = _ := congrArg
      (fun y : (PCDual.GZ.gamma P.q).Path → k => P.α ((boundariesZero P.E).mkQ (degreeProjection 0 y)))
      (L.apply_symm_apply x)

#print axioms canonicalChosenRaw_fullPathEnd_read
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
