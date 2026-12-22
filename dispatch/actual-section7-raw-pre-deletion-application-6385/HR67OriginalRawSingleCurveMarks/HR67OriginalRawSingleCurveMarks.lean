import HigherReconstruction.GZEndPCAugmentation
import HigherReconstruction.GZLiteralZeroTheorem

/-! On the actual two-vertex pre-deletion comparison the other split
idempotent is forced by the unit and the original free mark. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M} (D : EndAugmented (k:=k) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (gamma q))

private theorem originalTwoVertexUnit {q' : GradedQuiver (Option Unit) J} :
    vertex (k:=k) (q:=q') none + vertex (some ()) = PCDual.GZ.Literal.unit := by
  apply chart.values.injective
  rw [map_add]
  funext p
  simp only [Pi.add_apply, vertex, PCDual.GZ.Literal.unit, LinearEquiv.apply_symm_apply]
  by_cases h : p.arrows = []
  · cases hs : p.start with
    | none => simp [h, hs]
    | some i =>
      cases i
      simp [h, hs]
  · simp [h]

private theorem originalTwoVertexSectionUnit :
    D.pcSection (Pi.single none 1) + D.pcSection (Pi.single (some ()) 1) =
      (Canonical.start R ((C R M).data k)).unit.one := by
  have h : (Pi.single (none : Option Unit) (1 : k) : Option Unit → k) +
      Pi.single (some ()) 1 = 1 := by
    funext i
    cases i with
    | none => simp [Pi.single_apply]
    | some i =>
      cases i
      simp [Pi.single_apply]
  rw [← map_add, h]
  change (Canonical.presentation R ((C R M).data k)).E (D.i 1) =
    (Canonical.start R ((C R M).data k)).unit.one
  exact (congrArg (Canonical.presentation R ((C R M).data k)).E (map_one D.i)).trans
    (Canonical.presentation R ((C R M).data k)).one

theorem originalRawSingleCurve_read_all_vertices
    (F : (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)
    (i : Option Unit) :
    F.f.f (vertex (k:=k) (q:=gamma q) i) = D.pcSection (Pi.single i 1) := by
  have hf : F.f.f (vertex (k:=k) (q:=gamma q) none) = D.pcSection (Pi.single none 1) :=
    F.vertex.trans D.pc_free.symm
  cases i with
  | none => exact hf
  | some i =>
    cases i
    apply add_left_cancel (a := D.pcSection (Pi.single none 1))
    calc
      _ = F.f.f (vertex (k:=k) (q:=gamma q) none) + F.f.f (vertex (some ())) :=
        congrArg (fun z => z + F.f.f (vertex (some ()))) hf.symm
      _ = F.f.f (PCDual.GZ.Literal.unit (k:=k) (q:=gamma q)) := by
        rw [← map_add, originalTwoVertexUnit]
      _ = (Canonical.start R ((C R M).data k)).unit.one := F.one
      _ = _ := (originalTwoVertexSectionUnit D).symm

#print axioms originalRawSingleCurve_read_all_vertices
end HigherReconstruction.FiniteQuotient.Recognition
end
