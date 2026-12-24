import HigherReconstruction.PaperJoins.Sec075OriginalAugmentedVdBRawToAllVertexCoefficients
import HigherReconstruction.PaperJoins.Sec075OriginalAugmentedVdBToLiteralPresentation
import HigherReconstruction.PaperJoins.Sec075OriginalBothVertexReadsOfPointed

/-! On the actual single-curve two-block order, one original pointed,
unital pre-deletion VdB map gives both reads and hence the precise
canonical Blocks.Provides input of the original nonfinite branch.
No extra overBase premise, no new target, no choice of σ. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition IsLocalRing
open PCDual PCDual.Ordinary PCDual.Unbounded PCDual.Joint PCDual.GZ PCDual.GZ.Literal
open PCDual.GZ.Jacobi
open PCDual.GZ.Literal.OriginalRawRead75 PCDual.GZ.Literal.OriginalMarkedRead
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators

variable {k R M J : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete (maximalIdeal R) R] [Fintype J]
    (nf : IsEmpty (Corner R M))
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (roots : HHPrimitive.Block.RootCondition k)
    (listed : Single.Listed k (Stable R M))

include nf roots listed in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem originalProvidesOfPointedRaw78
    (D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (oneBlock R M))
    (q : GradedQuiver (Option Unit) J) (W : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q W)
    (hrev : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      gradient q W j p)
    (htime : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
      bracket q k Finset.univ i p)
    (raw : letI := residueFinite res
      (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
        (Raw.forget (E.differential.pc none)).data) :
    Provides M res := by
  letI := residueFinite res
  let X := (C R M).data k
  -- HasMarkedModel was defined with a generic Option V and the scoped
  -- classical equality on V. Match exactly that instance (1224 receipt).
  let d : DecidableEq (Option Unit) :=
    fun a b => @Option.instDecidableEq Unit (fun a b => Classical.propDecidable (a = b)) a b
  let v : Option Unit → Module.End R (R × M) :=
    fun i => D.i (@Pi.single (Option Unit) (fun _ => k) (fun _ => inferInstance) d i 1)
  let U := coefficientsOfRaw75 E none (Canonical.start R X) raw
  have marks : ∀ i : Option Unit,
      U.f ((PCDual.GZ.Literal.chart (k:=k) (q:=PCDual.GZ.gamma q)).values
        (PCDual.GZ.Literal.vertex i)) =
      (Canonical.presentation R X).E (v i) := by
    intro i
    refine (originalBothVertexReadsOfPointed75 D E U i).trans ?_
    apply congrArg (Canonical.presentation R X).E
    unfold v
    -- Exactly the existing JJCanonical.vertices technique: the two
    -- DecidableEq functions are propositionally identical. Do not
    -- elaborate a fresh implicit Pi.single in a change pattern.
    exact congrArg (fun d' : DecidableEq (Option Unit) =>
      D.i (@Pi.single (Option Unit) (fun _ => k) (fun _ => inferInstance) d' i 1))
      (Subsingleton.elim _ _)
  have weakU : QuasiIso U.chain := by
    change QuasiIso (coefficientsOfRaw75 E none (Canonical.start R X) raw).chain
    rw [coefficientsOfRaw_chain75]
    exact raw.quasi
  have free : v none = X.e := by
    refine Eq.trans ?_ D.free
    unfold v
    exact congrArg (fun d' : DecidableEq (Option Unit) =>
      D.i (@Pi.single (Option Unit) (fun _ => k) (fun _ => inferInstance) d' none 1))
      (Subsingleton.elim _ _)
  have total : (∑ i : Option Unit, v i) = 1 := by
    simpa only [v,d] using D.total
  obtain ⟨F,_,weakF⟩ :=
    restrictOriginalVdB75 (R:=R) X (none : Option Unit) E v free total U marks weakU
  have hD : HasMarkedModel (N:=fun _ : Unit => M) (oneBlock R M) res D := by
    refine ⟨J, inferInstance, q, W, E, normal, hrev, htime, ?_⟩
    -- Resolve the literal original marked vertex function before elaborating F.
    have h : ∃ F : OriginalArrow R E v,
        QuasiIso ((F.zero X (none : Option Unit) free total).extend
          (start_single R X)).chain := ⟨F,weakF⟩
    simpa only [v,d,X] using h
  obtain ⟨D₀,unq,iff⟩ := prescribed nf res roots listed
  exact iff.mpr (by rw [← unq D]; exact hD)

#print axioms originalProvidesOfPointedRaw78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
end
