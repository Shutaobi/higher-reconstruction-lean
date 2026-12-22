import HigherReconstruction.HR67OriginalRawSingleCurveFreeMark

/-! On the actual two-vertex pre-deletion comparison the other split
idempotent is forced by the unit and the original free mark. -/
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

private theorem originalTwoVertexUnit {q' : GradedQuiver (Option Unit) J} :
    PCDual.GZ.Literal.vertex (k:=k) (q:=q') none +
      PCDual.GZ.Literal.vertex (k:=k) (q:=q') (some ()) =
        PCDual.GZ.Literal.unit (k:=k) (q:=q') := by
  simpa only [Fintype.sum_option,Fintype.sum_unique] using
    (PCDual.GZ.Literal.unit_sum (k:=k) (q:=q'))

private theorem originalTwoVertexSectionUnit :
    D.pcSection (Pi.single none 1) + D.pcSection (Pi.single (some ()) 1) =
      (Canonical.start R ((C R M).data k)).unit.one := by
  have h : (Pi.single (none : Option Unit) (1 : k) : Option Unit → k) +
      Pi.single (some ()) 1 = 1 := by
    funext i
    cases i with
    | none => simp
    | some i =>
      cases i
      simp
  rw [← map_add, h]
  change (Canonical.presentation R ((C R M).data k)).E (D.i 1) =
    (Canonical.start R ((C R M).data k)).unit.one
  exact (congrArg (Canonical.presentation R ((C R M).data k)).E (map_one D.i)).trans
    (Canonical.presentation R ((C R M).data k)).one

theorem originalRawSingleCurve_read_all_vertices
    (F : (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)
    (i : Option Unit) :
    F.f.f (vertex (k:=k) (q:=PCDual.GZ.gamma q) i) = D.pcSection (Pi.single i 1) := by
  let S := Canonical.start R ((Standard.C R M).data k)
  let f : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q))
      →ₗ[k] Dual k S.space.V := F.f.f
  let j : (Option Unit → k) →ₗ[k] Dual k S.space.V := D.pcSection
  let v₀ := vertex (k:=k) (q:=PCDual.GZ.gamma q) none
  let v₁ := vertex (k:=k) (q:=PCDual.GZ.gamma q) (some ())
  have hf : f v₀ = j (Pi.single none 1) := originalRawSingleCurve_read_freeMark D E F
  cases i with
  | none => exact hf
  | some i =>
    cases i
    change f v₁ = j (Pi.single (some ()) 1)
    have hsum : v₀ + v₁ = unit (k:=k) (q:=PCDual.GZ.gamma q) := originalTwoVertexUnit
    have hF : f (unit (k:=k) (q:=PCDual.GZ.gamma q)) = (S.unit.one : Dual k S.space.V) :=
      F.one
    have hJ : j (Pi.single none 1) + j (Pi.single (some ()) 1) =
        (S.unit.one : Dual k S.space.V) := originalTwoVertexSectionUnit D
    apply add_left_cancel (a := j (Pi.single none 1))
    calc
      j (Pi.single none 1) + f v₁ = f v₀ + f v₁ :=
        congrArg (fun z : Dual k S.space.V => z + f v₁) hf.symm
      _ = f (v₀ + v₁) := (map_add f _ _).symm
      _ = f (unit (k:=k) (q:=PCDual.GZ.gamma q)) :=
        congrArg (fun z => f z) hsum
      _ = S.unit.one := hF
      _ = _ := hJ.symm

#print axioms originalRawSingleCurve_read_all_vertices
end HigherReconstruction.FiniteQuotient.Recognition
end
