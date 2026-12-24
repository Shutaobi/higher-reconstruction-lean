import HigherReconstruction.JKOriginal

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition IsLocalRing
open PCDual PCDual.Joint PCDual.GZ PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
  [IsAdicComplete (maximalIdeal R) R] [FiniteDimensional k (R ⧸ maximalIdeal R)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
/-- The unit and the marked free vertex of this one arrow determine both original reads. -/
theorem originalBothVertexReadsOfPointed75
    (D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (oneBlock R M))
    {q : GradedQuiver (Option Unit) J}
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (U : CoefficientArrow E none (Canonical.start R ((C R M).data k))) :
    ∀ i : Option Unit, U.f ((PCDual.GZ.Literal.chart (k:=k) (q:=PCDual.GZ.gamma q)).values
      (PCDual.GZ.Literal.vertex i)) =
      (Canonical.presentation R ((C R M).data k)).E (D.i (Pi.single i 1)) := by
  let P := Canonical.presentation R ((C R M).data k)
  let c := PCDual.GZ.Literal.chart (k:=k) (q:=PCDual.GZ.gamma q)
  let a := fun i : Option Unit => U.f (c.values (PCDual.GZ.Literal.vertex i))
  let b := fun i : Option Unit => P.E (D.i (Pi.single i 1))
  have free : D.i (Pi.single (none : Option Unit) (1:k)) = ((C R M).data k).e := by
    refine Eq.trans ?_ D.free
    apply congrArg D.i
    funext j
    cases j with
    | none => simp
    | some j => simp
  have h0 : a none = b none :=
    U.vertex.trans ((congrArg P.E free).trans P.vertex).symm
  have total : (∑ i : Option Unit, D.i (Pi.single i (1:k))) = 1 := by
    rw [← map_sum]
    calc
      _ = D.i 1 := by
        apply congrArg D.i
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      _ = 1 := map_one D.i
  have hsum : (∑ i : Option Unit, a i) = ∑ i : Option Unit, b i := by
    calc
      (∑ i : Option Unit, a i) = U.f (c.values (∑ i : Option Unit,
          PCDual.GZ.Literal.vertex (k:=k) (q:=PCDual.GZ.gamma q) i)) := by
        simp only [a,map_sum]
      _ = (Canonical.start R ((C R M).data k)).unit.one := by
        rw [PCDual.GZ.Literal.unit_sum]; exact U.one
      _ = P.E 1 := P.one.symm
      _ = P.E (∑ i : Option Unit, D.i (Pi.single i (1:k))) := congrArg P.E total.symm
      _ = ∑ i : Option Unit, b i := by simp only [b,map_sum]
  have enum : (Finset.univ : Finset (Option Unit)) = {none, some ()} := by
    ext i
    cases i with
    | none => simp
    | some u => cases u; simp
  rw [enum] at hsum
  have hab : a none + a (some ()) = b none + b (some ()) := by simpa using hsum
  rw [h0] at hab
  intro i
  cases i with
  | none => exact h0
  | some u => cases u; exact add_left_cancel hab

#print axioms originalBothVertexReadsOfPointed75
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
end
