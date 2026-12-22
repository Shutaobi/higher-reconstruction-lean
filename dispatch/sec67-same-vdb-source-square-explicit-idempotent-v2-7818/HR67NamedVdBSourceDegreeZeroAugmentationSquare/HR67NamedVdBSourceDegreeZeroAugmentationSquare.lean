import HigherReconstruction.GZEndMarkedModel
import HigherReconstruction.HR67GZOriginalHZeroFirstLengthCut
import HigherReconstruction.HR67GZNativeDegreeZeroAugmentationSquare
import HigherReconstruction.HR67OriginalRawChosenZeroArrayAugment

/-! Application to the original marked augmented End of the supplied
Van den Bergh witness in the existing literal-output format. The
weak arrow is retained verbatim; neither the source nor its original
map is replaced by a fixed single-curve P. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open PCDual.GZ.OriginalTensorWords
open scoped Classical BigOperators

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

/-- The same named weak source gives its actual degree-zero augmentation
comparison and puts every degree-minus-one boundary in the algebraic
square of the actual completed source augmentation, with finite products
of complete positive degree-zero series. -/
theorem markedVdBSource_degreeZeroBoundaryAugmentationSquare
    (h : HasMarkedModel a res D) :
    letI := residueFinite res
    let X := (Standard.C R M).data k
    let d₁ : DecidableEq (Option Unit) :=
      @Option.instDecidableEq Unit (fun i j => Classical.propDecidable (i = j))
    let v : Option Unit → Module.End R (R × M) :=
      fun i => D.i (@Pi.single (Option Unit) (fun _ => k) _ d₁ i (1 : k))
    let hfree : v none = X.e := D.free
    let htotal : (∑ i, v i) = 1 := D.total
    ∃ (J : Type) (fin : Fintype J) (q : GradedQuiver (Option Unit) J)
      (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)),
      letI := fin
      Normal q W ∧
      (∀ j p, E.d (Literal.single (q:=q) (q.dst j) [PCDual.GZ.reverse j]) p = gradient q W j p) ∧
      (∀ i p, E.d (Literal.single (q:=q) i [PCDual.GZ.time i]) p = bracket q k Finset.univ i p) ∧
      ∃ (F : OriginalArrow R E v)
          (weak : QuasiIso ((F.zero X none hfree htotal).extend (start_single R X)).chain),
        (∀ z : ZeroArray k (PCDual.GZ.gamma q),
          D.π (originalRawChosenZeroArrayValue E
            (((F.zero X none hfree htotal).extend (start_single R X)).raw weak) z) =
              originalNativeZeroAugment z) ∧
        ∀ z ∈ boundariesZero E,
          (show OriginalFullPathRing k (PCDual.GZ.gamma q) from extendLinear 0 z) ∈
              (originalFullPathAugmentationIdeal (k:=k) (PCDual.GZ.gamma q))^2 ∧
          ∃ f g : Letter (Option Unit) J → ZeroArray k (PCDual.GZ.gamma q),
            (∀ j, originalNativeZeroAugment (f j) = 0) ∧
            (∀ j, originalNativeZeroAugment (g j) = 0) ∧
            z = ∑ j : Letter (Option Unit) J, zeroMul (f j) (g j) := by
  letI := residueFinite res
  obtain ⟨J, fin, q, W, E, normal, rev, timeRows, F, weak⟩ := h
  letI := fin
  let X := (Standard.C R M).data k
  let T := ((F.zero X none D.free D.total).extend (start_single R X)).raw weak
  have haug (z : ZeroArray k (PCDual.GZ.gamma q)) :
      D.π (originalRawChosenZeroArrayValue E T z) = originalNativeZeroAugment z :=
    originalRawChosenZeroArrayValue_augment_fromPCEmpty D E T z
  refine ⟨J, fin, q, W, E, normal, rev, timeRows, F, weak, haug, ?_⟩
  intro z hz
  have hz₁ : JetQuotient.cut pathLength 1 z = 0 :=
    LinearMap.mem_ker.mp ((originalNativeHZero_firstLengthCut_boundary E W normal rev timeRows) hz)
  have hz₂ : (show OriginalFullPathRing k (PCDual.GZ.gamma q) from extendLinear 0 z) ∈
      (originalFullPathAugmentationIdeal (k:=k) (PCDual.GZ.gamma q))^2 :=
    (originalNativeDegreeZeroAugmentationSquare_iff (PCDual.GZ.gamma q) z).mpr hz₁
  exact ⟨hz₂, (originalNativeDegreeZeroAugmentationSquare_factorization (PCDual.GZ.gamma q) z).mp hz₂⟩

#print axioms markedVdBSource_degreeZeroBoundaryAugmentationSquare
end HigherReconstruction.FiniteQuotient.Recognition
end
