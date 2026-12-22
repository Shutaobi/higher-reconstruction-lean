import HigherReconstruction.HR67GZOriginalNativeVertexScalarSection
import HigherReconstruction.HR67OriginalRawSingleCurveMarks
import HigherReconstruction.HR67OriginalRawChosenPCEmptyCoordinate

/-! The one supplied original pre-deletion Raw arrow preserves both
split-vertex maps on the complete PC carrier. The result is on that
actual arrow, not one substituted after taking cohomology. -/

noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords
open scoped Classical BigOperators

private theorem originalTwoVertexSection_map_sum
    {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (g : (Option Unit → k) →ₗ[k] W) (v : Option Unit → V)
    (h : ∀ i, f (v i) = g (Pi.single i (1 : k))) (s : Option Unit → k) :
    f (∑ i : Option Unit, s i • v i) = g s := by
  have hsum : (∑ i : Option Unit, s i • Pi.single i (1 : k)) = s := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hji), smul_zero]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  calc
    _ = ∑ i : Option Unit, s i • f (v i) := by simp only [map_sum, map_smul]
    _ = ∑ i : Option Unit, g (s i • Pi.single i (1 : k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h i, map_smul]
    _ = g (∑ i : Option Unit, s i • Pi.single i (1 : k)) :=
      (map_sum g (fun i : Option Unit => s i • Pi.single i (1 : k)) (Finset.univ : Finset (Option Unit))).symm
    _ = _ := congrArg (fun w : Option Unit → k => g w) hsum

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J}
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

theorem originalRawSingleCurve_preserves_pcSection (s : Option Unit → k) :
    F.f.f (originalNativeVertexScalarSection (PCDual.GZ.gamma q) s) = D.pcSection s := by
  let S := Canonical.start R ((Standard.C R M).data k)
  let f : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q))
      →ₗ[k] Dual k S.space.V := F.f.f
  let g : (Option Unit → k) →ₗ[k] Dual k S.space.V := D.pcSection
  let v : Option Unit → Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q)) :=
    fun i => PCDual.GZ.Literal.vertex (k:=k) (q:=PCDual.GZ.gamma q) i
  have hv (i : Option Unit) : f (v i) = g (Pi.single i (1 : k)) :=
    originalRawSingleCurve_read_all_vertices D E F i
  change f (∑ i : Option Unit, s i • v i) = g s
  exact originalTwoVertexSection_map_sum f g v hv s

theorem originalRawSingleCurve_preserves_pcAugment
    (x : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q))) :
    D.pcRead (F.f.f x) = originalNativeZeroAugment (degreeProjection 0 (chart.values x)) := by
  funext i
  have h := originalRawChosenPCRead_emptyCoordinate D E F x i
  change D.pcRead (F.f.f x) i =
    chart.values x (originalNativeEmptyPath (PCDual.GZ.gamma q) i) at h
  exact h.trans
    (originalNativeZeroAugment_projection_read (PCDual.GZ.gamma q) (chart.values x) i).symm

#print axioms originalRawSingleCurve_preserves_pcSection
#print axioms originalRawSingleCurve_preserves_pcAugment
end HigherReconstruction.FiniteQuotient.Recognition
end
