import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRawHZero
import HigherReconstruction.HR67OriginalRawChosenStableFirstSurvivingEquiv
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare

/-! On the original marked model of the §7 root boundary, the
surviving first-jet comparison reads the original coefficients of
each degree-zero array after applying that very model's α and taking
the original stable quotient. No cross-side map is asserted. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput

variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

theorem canonicalChosenRaw_survivingFirst_coeff
    (z : ZeroArray k (PCDual.GZ.gamma P.q))
    (p : OriginalNativeFirstSurvivingPath (PCDual.GZ.gamma P.q)) :
    letI := residueFinite res
    letI := P.fin
    originalRawChosenStableFirstSurvivingEquiv D P.E P.W P.normal
      P.reverse_rule P.time_rule (canonicalChosenRaw a res P)
      (Ideal.Quotient.mkₐ k I₀ (q₀ (P.α ((boundariesZero P.E).mkQ z)))) p =
      JetQuotient.cut (pathLength (q:=PCDual.GZ.gamma P.q)) 1 z p.val := by
  letI := residueFinite res
  letI := P.fin
  let F := canonicalChosenRaw a res P
  let π : Module.End R (R × M) →ₐ[k] (A₀ ⧸ I₀) :=
    (Ideal.Quotient.mkₐ k I₀).comp q₀
  let Ξ := originalRawChosenStableFirstSurvivingEquiv D P.E P.W
    P.normal P.reverse_rule P.time_rule F
  let x : Module.End R (R × M) := originalRawChosenZeroArrayValue P.E F z
  let y : Module.End R (R × M) := P.α ((boundariesZero P.E).mkQ z)
  have hx : x = y := canonicalChosenRaw_hZero a res P ((boundariesZero P.E).mkQ z)
  let read : Module.End R (R × M) → k := fun v => Ξ (π v) p
  change read y = _
  calc
    read y = read x := congrArg read hx.symm
    _ = originalRawChosenFirstLengthCut P.E P.W P.normal P.reverse_rule P.time_rule F x p.val :=
      originalRawChosenStableFirstSurvivingEquiv_mk_coeff D P.E P.W
        P.normal P.reverse_rule P.time_rule F x p
    _ = _ := congrFun (originalRawChosenFirstLengthCut_value P.E P.W P.normal
      P.reverse_rule P.time_rule F z) p.val

#print axioms canonicalChosenRaw_survivingFirst_coeff
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
