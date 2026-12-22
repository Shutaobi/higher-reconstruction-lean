import HigherReconstruction.DiagonalBRTVCanonicalKnorrerCommon21
import HigherReconstruction.DiagonalBRTVActualCanonicalSupportOfWholePerf21
import HigherReconstruction.DiagonalBRTVActualCanonicalAtClosedPointPublished21

/-! The same canonical padded quotient gives the whole dg Perf route.
Apply the intrinsic finite-End cuts to those precise endpoints and that
route, without assuming a residue-to-residue map. This is the
(iii) → (iv) → (i) route, not the direct primitive-corner proof. -/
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

def actualCanonicalKnorrerWholePerf21
    (s : Fibre k R F) (t : Fibre k R' G)
    (a : Affine F) (b : Affine G)
    (pL : ConstructedProjectiveQuartetInputs31 s)
    (pR : ConstructedProjectiveQuartetInputs31 t)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (e : rings F m ≃ₐ[k] rings G n)
    (padL : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)))
    (padR : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate G n) e))
    (period : Periodicity k)
    (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model) :
    OnPerfect (S₀).model (T₀).model :=
  Hyperbolic.full period hF hG sqF sqG
    (canonicalKnorrerCommon21 e hF hG padL padR) (pL.orlov31 a) (pR.orlov31 b) P Q

variable [IsNoetherianRing R] [IsNoetherianRing R']
  {l : I → P k I} {r : J → P k J}

theorem actualCanonicalKnorrerSupportedPerf21
    (s : Fibre k R F) (t : Fibre k R' G)
    (a : Affine F) (b : Affine G)
    (pL : ConstructedProjectiveQuartetInputs31 s)
    (pR : ConstructedProjectiveQuartetInputs31 t)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (hbF : Splits F l) (hbG : Splits G r)
    (hOrderF : LiteralStandardTakahashiPublished21 k s)
    (hOrderG : LiteralStandardTakahashiPublished21 k t)
    (e : rings F m ≃ₐ[k] rings G n)
    (padL : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)))
    (padR : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate G n) e))
    (period : Periodicity k)
    (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left = P₀ ∧ q.right = P₁ := by
  let p := actualCanonicalKnorrerWholePerf21
    s t a b pL pR hF hG sqF sqG e padL padR period P Q
  have cL : Hyperbolic.AtClosedPoint (S₀) :=
    actualCanonicalAtClosedPointOfStandardPublished21 s pL a hF sqF hbF hOrderF
  have cR : Hyperbolic.AtClosedPoint (T₀) :=
    actualCanonicalAtClosedPointOfStandardPublished21 t pR b hG sqG hbG hOrderG
  exact actualCanonicalSupportOfWholePerf21 s t a b pL pR hF hG sqF sqG cL cR p P₀ P₁

#print axioms actualCanonicalKnorrerWholePerf21
#print axioms actualCanonicalKnorrerSupportedPerf21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
