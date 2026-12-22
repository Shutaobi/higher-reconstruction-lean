import HigherReconstruction.PeifferBoothNativeRightChainCohClass31

/-! Explicit lifts of a fixed target cocycle from an already given native
lift equation. Both witnesses are projected by the actual idempotent,
in exactly their old degrees. No source quasi-isomorphism is presumed. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) {D E : NativeRightCochain31 (Module.End T G)}
  (f : NativeRightChain31 D E)

theorem nativeRightChainCut_targetLift_of_equation31 (n : ℤ)
    (y : C.NativeRightCut31 (E.X (n + 1))) (x : D.X (n + 1)) (w : E.X n)
    (hx : D.d (n + 1) x = 0) (h : f.app (n + 1) x + E.d n w = y.val) :
    (C.nativeRightCochainCut31 D).d (n + 1)
        (C.nativeRightCochainCutProjectRep31 D (n + 1) x) = 0 ∧
      (C.nativeRightChainCut31 f).app (n + 1)
          (C.nativeRightCochainCutProjectRep31 D (n + 1) x) +
        (C.nativeRightCochainCut31 E).d n (C.nativeRightCochainCutProjectRep31 E n w) = y := by
  refine ⟨C.nativeRightCochainCut_projectRep_cycle31 D (n + 1) x hx, ?_⟩
  rw [C.nativeRightChainCut_projectRep_natural31 f (n + 1) x]
  apply Subtype.ext
  change op C.e • (f.app (n + 1) x) + E.d n (op C.e • w) = y.val
  have hy : op C.e • y.val = y.val := y.property
  calc
    _ = op C.e • (f.app (n + 1) x + E.d n w) := by rw [map_smul, smul_add]
    _ = y.val := (congrArg (fun z : E.X (n + 1) => op C.e • z) h).trans hy

#print axioms nativeRightChainCut_targetLift_of_equation31
end HigherReconstruction.FiniteQuotient.Corner
