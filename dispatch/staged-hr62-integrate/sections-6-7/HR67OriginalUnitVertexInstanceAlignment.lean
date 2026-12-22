import HigherReconstruction.HR67PiSingleDecidableEq
import HigherReconstruction.GZEndMarkedModel

/-! Align the original generic End augmentation with its literal
`Option Unit` coordinates; no H⁰ algebra or dg model is involved. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)

namespace OriginalSingleCurveHZeroInput

theorem canonicalChosenRaw_free_total (D : EndAugmented (k:=k) a) :
    let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
    v none = ((Standard.C R M).data k).e ∧ (∑ i, v i) = 1 := by
  let d₁ : DecidableEq (Option Unit) :=
    @Option.instDecidableEq Unit (fun i j => Classical.propDecidable (i = j))
  let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  let v' : Option Unit → Module.End R (R × M) :=
    fun i => D.i (@Pi.single (Option Unit) (fun _ => k) _ d₁ i (1 : k))
  have hv : v = v' := by
    funext i
    have h :
        (Pi.single i (1 : k) : Option Unit → k) =
          @Pi.single (Option Unit) (fun _ => k) _ d₁ i (1 : k) :=
      originalPiSingle_decidableEq_congr inferInstance d₁ i (1 : k)
    exact congrArg (fun x : Option Unit → k => D.i x) h
  have hfree : v' none = ((Standard.C R M).data k).e := D.free
  have htotal : (∑ i, v' i) = 1 := D.total
  exact ⟨(congrFun hv none).trans hfree,
    (congrArg (fun w : Option Unit → Module.End R (R × M) => ∑ i, w i) hv).trans htotal⟩

#print axioms canonicalChosenRaw_free_total
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
