import HigherReconstruction.GZTheorem

/-! One original marked comparison suffices in §6.5. Direction is from
the minimal completed Ginzburg model to the literal canonical Λ endpoint.
The external CY and completed structure theorems are not proved here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct
open HigherReconstruction.Moser
open Ordinary Unbounded Joint
open HigherReconstruction.PCTensor HigherReconstruction.PCTensor.Words
open HigherReconstruction.PCTensor.Bar HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower HigherReconstruction.CompletedBarAdicProducts
open scoped Classical
universe u
variable {k I J : Type u} [Field k] [Fintype J]
  {q : GradedQuiver I J} {e : I} {W : Series k J}
  {R Λ : Type u} [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HigherReconstruction.HAdjoin.Data k Λ) {T : PC k}
  (P : Presentation q e T W)

def backwardMarked (f : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget T).data) :
    Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget T) :=
  .bwd (.nil _) f

def marked_target (hc : Function.Bijective (scalar R X))
    (f : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget T).data) :
    DG.Zigzag (Source.dg X) P.target.dg :=
  bridge R X hc (backwardMarked R X f) P

include P in
theorem ordinary_ginzburg_of_marked_arrow (hc : Function.Bijective (scalar R X))
    (f : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget T).data) :
    Normal q W ∧ Normal q (cut q e W) ∧
      (∀ n, trace k J (cut q e W n) = eraseCyc (survives q e) k (trace k J (W n))) ∧
      ∃! S : Target q e (cut q e W), Nonempty (DG.Zigzag (Source.dg X) S.dg) :=
  ordinary_ginzburg R X hc ⟨T, ⟨backwardMarked R X f⟩, ⟨P⟩⟩

#print axioms backwardMarked
#print axioms marked_target
#print axioms ordinary_ginzburg_of_marked_arrow
end HigherReconstruction.PCDual.GZ
