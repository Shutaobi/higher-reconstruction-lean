import HigherReconstruction.HHBarFullPull
import HigherReconstruction.HHLinearResolved
import HigherReconstruction.HHBarZero

/-!
# §4 (4.2) with unnormalized Hochschild cochains

The k-linear comparison is induced by the checked normalized inclusion
and resolution lifts. The formula on arbitrary Q-side cohomology classes
uses the inverse of the genuine inclusion, not a choice of representatives.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.HHArityCone

universe u
variable {k A B R Q S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {M : Model k A R} {N : Model k B R} {P : DGSide N Q} {U : RightAct k R S}
    (D E : Resolution P U) (W : RightAct k R T) (t : Transition M N)
    (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))

noncomputable def fullEq42 (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (r : ℤ) :
    (full M (homActions U W)).H (r-1) ≃ₗ[k] ResolvedH D W r :=
  (comparison M (homActions U W) r).symm.trans (eq42ExtLinear D W t hm qi r)

include hm qi in
theorem fullEq42_change (r : ℤ) (x : (full M (homActions U W)).H (r-1)) :
    transitionLinear D E W r (fullEq42 D W t hm qi r x) = fullEq42 E W t hm qi r x :=
  eq42ExtLinear_change D E W t hm qi r ((comparison M (homActions U W) r).symm x)

theorem normalize_pull (r : ℤ) (x : (full N (homActions U W)).H (r-1)) :
    (comparison M (homActions U W) r).symm ((fullChain (homActions U W) t).onH (r-1) x) =
      (t.linearPullback (homActions U W)).onH (r-1) ((comparison N (homActions U W) r).symm x) := by
  apply (comparison M (homActions U W) r).injective
  rw [LinearEquiv.apply_symm_apply,← comparison_natural,LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 600000 in
include hm qi in
theorem fullEq42_pull (r : ℤ) (f : D.Lift (normalResolution P U))
    (x : (full N (homActions U W)).H (r-1)) :
    fullEq42 D W t hm qi r ((fullChain (homActions U W) t).onH (r-1) x) =
      (liftLinear W f).onH (r-1) (linearNormalResolvedH P U W r
        (barToNormal P U W r (linearEvalH U W N r ((comparison N (homActions U W) r).symm x)))) :=
  (congrArg (eq42ExtLinear D W t hm qi r) (normalize_pull W t r x)).trans
    (eq42ExtLinear_pull D W t hm qi r f ((comparison N (homActions U W) r).symm x))

#print axioms fullEq42
#print axioms fullEq42_change
#print axioms fullEq42_pull
end HigherReconstruction.HHBarMap.Normalization

