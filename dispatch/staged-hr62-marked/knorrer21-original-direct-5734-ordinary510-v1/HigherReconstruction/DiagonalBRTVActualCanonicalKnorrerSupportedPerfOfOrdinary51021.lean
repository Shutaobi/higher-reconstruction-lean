import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerf21
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrdinarySupport51021
import HigherReconstruction.DiagonalBRTVNativeFibreBaseDepthStacks090R31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31

/-! Consume original 5734 with its two native hOrder fields proved
from the named ordinary Takahashi 5.10 input on the two original
rings. The literal cardinality and base-depth witnesses use the
original nonzero singular equations and named Stacks 090R. No
new support geometry, no new stable equivalence, and no alteration
of the prescribed whole/supported perfect models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Hyperbolic SYStalk.OmegaCup31
universe u
variable {k I J R R' : Type u} [Field k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing R'] [Algebra k R'] [IsLocalRing R']
variable {F : P k I} {G : P k J} {m n : ℕ}
variable [IsLocalRing (rings F m)]
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

variable [IsNoetherianRing R] [IsNoetherianRing R']
  {l : I → P k I} {r : J → P k J}

theorem actualCanonicalKnorrerSupportedPerfOfOrdinary51021
    (s : Fibre k R F) (t : Fibre k R' G)
    (a : Affine F) (b : Affine G)
    (pL : ConstructedProjectiveQuartetInputs31 s)
    (pR : ConstructedProjectiveQuartetInputs31 t)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (hbF : Splits F l) (hbG : Splits G r)
    (stacksF : NativeDepthSingletonExtendStacks090R31 (P k I))
    (stacksG : NativeDepthSingletonExtendStacks090R31 (P k J))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takG : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1))
    (e : rings F m ≃ₐ[k] rings G n)
    (padL : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)))
    (padR : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate G n) e))
    (period : Periodicity k)
    (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left = P₀ ∧ q.right = P₁ := by
  let dF : ℕ := Fintype.card I - 1
  let dG : ℕ := Fintype.card J - 1
  have hcF : Fintype.card I = dF + 1 := nonzeroEquationCardPred31 sqF hF
  have hcG : Fintype.card J = dG + 1 := nonzeroEquationCardPred31 sqG hG
  have orderF : LiteralStandardTakahashiPublished21 k s :=
    literalStandardTakahashi_of_ordinarySupportInverse51021 s a dF hcF
      (actualNativeFibreBaseDepth_of_Stacks090R31 s a dF hcF stacksF) takF
  have orderG : LiteralStandardTakahashiPublished21 k t :=
    literalStandardTakahashi_of_ordinarySupportInverse51021 t b dG hcG
      (actualNativeFibreBaseDepth_of_Stacks090R31 t b dG hcG stacksG) takG
  exact actualCanonicalKnorrerSupportedPerf21 s t a b pL pR hF hG sqF sqG hbF hbG
    orderF orderG e padL padR period P Q P₀ P₁

#print axioms actualCanonicalKnorrerSupportedPerfOfOrdinary51021
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
