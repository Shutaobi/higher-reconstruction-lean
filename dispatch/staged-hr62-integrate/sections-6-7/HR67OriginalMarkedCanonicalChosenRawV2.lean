import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.HR67GZCanonicalArrowWeak

/-! Use the canonical pre-deletion Raw arrow of the very same `α`
in the original marked input. The all-degree condition comes from
that input's original Raw model, not from a first-jet comparison. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput

/-- The generic original End augmentation and the literal Unit model
use the same `Pi.single` coordinates. Align their decidability witnesses
without modifying the chosen vertices. -/
theorem canonicalChosenRaw_free_total (D : EndAugmented (k:=k) a) :
    let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
    v none = ((Standard.C R M).data k).e ∧ (∑ i, v i) = 1 := by
  let d₀ : DecidableEq (Option Unit) := inferInstance
  let d₁ : DecidableEq (Option Unit) :=
    @Option.instDecidableEq Unit (fun i j => Classical.propDecidable (i = j))
  have hd : d₀ = d₁ := by
    funext i j
    exact Subsingleton.elim _ _
  let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  let v' : Option Unit → Module.End R (R × M) :=
    fun i => D.i (@Pi.single (Option Unit) (fun _ => k) _ d₁ i (1 : k))
  have hv : v = v' := by
    funext i
    exact congrArg (fun d : DecidableEq (Option Unit) =>
      D.i (@Pi.single (Option Unit) (fun _ => k) _ d i (1 : k))) hd
  have hfree : v' none = ((Standard.C R M).data k).e := D.free
  have htotal : (∑ i, v' i) = 1 := D.total
  exact ⟨(congrFun hv none).trans hfree,
    (congrArg (fun w : Option Unit → Module.End R (R × M) => ∑ i, w i) hv).trans htotal⟩

variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

def canonicalChosenRaw :
    letI := residueFinite res
    (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (P.E.differential.pc none)).data := by
  letI := residueFinite res
  let X := (Standard.C R M).data k
  let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  have hmark : v none = X.e ∧ (∑ i, v i) = 1 := canonicalChosenRaw_free_total a D
  let C : CoefficientArrow P.E none (Canonical.start R X) :=
    canonicalHZeroCoefficientArrow (e:=none) R X P.E v P.α P.cont P.marked hmark.1 hmark.2
  have hC : CompletedFiltration.QuasiIso C.chain :=
    canonicalHZeroCoefficientArrow_quasiIso (e:=none) R X P.E
      v P.α P.cont P.marked hmark.1 hmark.2 P.model
  exact C.raw hC

#print axioms canonicalChosenRaw_free_total
#print axioms canonicalChosenRaw
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
