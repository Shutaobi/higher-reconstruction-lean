import HigherReconstruction.PaperJoins.Sec078SuppliedOriginalMarkedVdBProvidesFromSingleRawMap

/-! Replace the two nonfinite Provides ports by their actual literal
marked pre-deletion VdB arrows on the original push modules. The old
same-f comparison remains the consumer; recover the listed labels
using the actual algebra and the single left Brown-Wemyss input. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition IsLocalRing
open PCDual PCDual.Ordinary PCDual.Unbounded PCDual.Joint PCDual.GZ PCDual.GZ.Literal
open PCDual.GZ.Jacobi
open PCDual.GZ.Literal.OriginalRawRead75 PCDual.GZ.Literal.OriginalMarkedRead
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators

variable {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

/- The actual pre-deletion marked VdB model of the given original
two-block End order. Each field is exactly an input of the already
verified originalProvidesOfPointedRaw78; it includes the literal raw
arrow, not the desired post-deletion conclusion. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
structure OriginalPointedRawVdB78 (M : Type)
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))) where
  J : Type
  [finiteJ : Fintype J]
  D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (oneBlock R M)
  q : GradedQuiver (Option Unit) J
  W : Moser.Series k J
  E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)
  normal : Normal q W
  hrev : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
    gradient q W j p
  htime : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
    bracket q k Finset.univ i p
  raw : letI := residueFinite res
    (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data

variable {M : Type}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    {res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem OriginalPointedRawVdB78.provides (F : OriginalPointedRawVdB78 (k:=k) (R:=R) M res)
    (nf : IsEmpty (Corner R M)) (roots : HHPrimitive.Block.RootCondition k)
    (listed : Single.Listed k (Stable R M)) : Provides M res := by
  letI := F.finiteJ
  exact originalProvidesOfPointedRaw78 nf res roots listed F.D F.q F.W F.E
    F.normal F.hrev F.htime F.raw

#print axioms OriginalPointedRawVdB78.provides
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

end
