import HigherReconstruction.HR67GZOriginalNativeVertexScalarSection
import HigherReconstruction.HR67OriginalRawSingleCurveMarks
import HigherReconstruction.HR67OriginalRawPCVertexAugmentationRead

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
  have hs : s none • (Pi.single none (1 : k) : Option Unit → k) +
      s (some ()) • Pi.single (some ()) (1 : k) = s := by
    funext i
    cases i with
    | none => simp
    | some i =>
      cases i
      simp
  rw [Fintype.sum_option, Fintype.sum_unique]
  calc
    _ = s none • f (v none) + s (some ()) • f (v (some ())) := by
      rw [map_add, map_smul, map_smul]
    _ = s none • g (Pi.single none 1) + s (some ()) • g (Pi.single (some ()) 1) := by
      rw [h none, h (some ())]
    _ = g (s none • Pi.single none (1 : k) + s (some ()) • Pi.single (some ()) (1 : k)) := by
      rw [map_add, map_smul, map_smul]
    _ = _ := congrArg (fun w : Option Unit → k => g w) hs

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

#print axioms originalRawSingleCurve_preserves_pcSection
#print axioms originalRawSingleCurve_preserves_pcAugment
end HigherReconstruction.FiniteQuotient.Recognition
end
