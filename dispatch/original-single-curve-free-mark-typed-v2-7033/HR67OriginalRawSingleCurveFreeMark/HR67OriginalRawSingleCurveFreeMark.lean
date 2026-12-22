import HigherReconstruction.GZEndPCAugmentation
import HigherReconstruction.GZLiteralAllVertices

/-! The supplied comparison (F) sends its original free vertex to the
same split End projector. Only the decision procedure in the coordinate
delta is changed here; there is no new mark. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

theorem originalRawSingleCurve_read_freeMark
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data) :
    F.f.f (vertex (k:=k) (q:=PCDual.GZ.gamma q) none) = D.pcSection (Pi.single none 1) := by
  let S := Canonical.start R ((Standard.C R M).data k)
  have hs : (Pi.single (none : Option Unit) (1 : k) : Option Unit → k) =
      @Pi.single (Option Unit) (fun _ => k) _
        (@Option.instDecidableEq Unit (fun u v => Classical.propDecidable (u = v))) none (1 : k) := by
    let d₀ : DecidableEq (Option Unit) := inferInstance
    let d₁ : DecidableEq (Option Unit) :=
      @Option.instDecidableEq Unit (fun u v => Classical.propDecidable (u = v))
    have hd : d₀ = d₁ := by
      funext u v
      exact Subsingleton.elim _ _
    exact congrArg (fun d : DecidableEq (Option Unit) =>
      @Pi.single (Option Unit) (fun _ => k) _ d none (1 : k)) hd
  have hF : F.f.f (vertex (k:=k) (q:=PCDual.GZ.gamma q) none) = S.data.e := F.vertex
  calc
    _ = S.data.e := hF
    _ = D.pcSection (@Pi.single (Option Unit) (fun _ => k) _
        (@Option.instDecidableEq Unit (fun u v => Classical.propDecidable (u = v))) none (1 : k)) :=
      D.pc_free.symm
    _ = _ := congrArg (fun x : Option Unit → k => D.pcSection x) hs.symm

#print axioms originalRawSingleCurve_read_freeMark
end HigherReconstruction.FiniteQuotient.Recognition
end
