import HigherReconstruction.DiagonalKnorrerEndpoint
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31

/-! The reverse Perf consumer on the two actual canonical SY models.
The input is the paper's arbitrary Perf-level Morita equivalence,
not an already descended route and not a marked equivalence. The
two finite-End criteria are about the two very same whole models.
Their separately checked production is not assumed by the construction
of the Perf-equivalence itself. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I J R R' : Type u} [Field k] [Fintype I] [Fintype J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing R'] [Algebra k R'] [IsLocalRing R']
variable {F : P k I} {G : P k J}
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

/-- Descend the given Morita route along the actual Yoneda collapses
of the same Coker models, cut by the actual degree-zero predicate, and
re-extend to the two prescribed supported Perf presentations. -/
theorem actualCanonicalSupportOfWholePerf21
    (s : Fibre k R F) (t : Fibre k R' G) (a : Affine F) (b : Affine G)
    (pL : ConstructedProjectiveQuartetInputs31 s)
    (pR : ConstructedProjectiveQuartetInputs31 t)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (cL : Hyperbolic.AtClosedPoint (S₀)) (cR : Hyperbolic.AtClosedPoint (T₀))
    (p : OnPerfect (S₀).model (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left=P₀ ∧ q.right=P₁ := by
  classical
  let V : Orlov s (S₀) (ordinary F) := pL.orlov31 a
  let V' : Orlov t (T₀) (ordinary G) := pR.orlov31 b
  let r : Route (S₀).model (T₀).model :=
    p.descend (Hyperbolic.singular_ready hF sqF V) (Hyperbolic.singular_ready hG sqG V')
  obtain ⟨r'⟩ := Hyperbolic.on_hulls cL cR r
  exact ⟨r'.onPerfect (Hyperbolic.supported_ready hF sqF V) P₀ P₁,rfl,rfl⟩

#print axioms actualCanonicalSupportOfWholePerf21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
