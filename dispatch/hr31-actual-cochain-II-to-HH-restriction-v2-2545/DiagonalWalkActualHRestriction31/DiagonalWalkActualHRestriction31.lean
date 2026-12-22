import HigherReconstruction.DiagonalWalkActualCochainRestriction31
import HigherReconstruction.DiagonalWalkActualClasses31

/-! Restriction of the literal original cochains induces the actual
cohomology class map. This retains its original cycle representative. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower DiagonalEnriched
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {A : L.Embedding M}
variable (q : Total A)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000

def actualWalkPullH31 (r : ℤ) :
    H (actualWalkHochschild31 M) r →ₗ[k] H (actualWalkHochschild31 L) r :=
  (exacts (actualWalkHochschild31 M) r).mapQ (exacts (actualWalkHochschild31 L) r)
    (actualWalkPullCycles31 q r)
    (fun a ha => actualWalkPull31_boundary q a.val ha)

theorem actualWalkPullCycles31_literal {r : ℤ} (c : Walk.Cycle M r) :
    actualWalkPullCycles31 q r (actualWalkCycle31 c) = actualWalkCycle31 (Cycle.restrict q c) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x y a
  apply (q x y (a.deg+r)).injective
  have H := rawPull31_fits q (rawOfTerms31 c.terms) a rfl
  have hc := Cycle.restrict_eq q c a (rfl : a.deg+r=a.deg+r)
  calc
    _ = rawCoeff31 (rawOfTerms31 c.terms) (a.map A) (by rw [deg_map]) := H
    _ = c.terms (a.map A) (by rw [deg_map]) := rawOfTerms_eval31 c.terms _ _
    _ = _ := hc.symm

theorem actualWalkPullH31_literal {r : ℤ} (c : Walk.Cycle M r) :
    actualWalkPullH31 q r (actualWalkClass31 c) = actualWalkClass31 (Cycle.restrict q c) :=
  congrArg (cls (actualWalkHochschild31 L) r) (actualWalkPullCycles31_literal q c)

#print axioms actualWalkPullH31
#print axioms actualWalkPullCycles31_literal
#print axioms actualWalkPullH31_literal
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
