import HigherReconstruction.DiagonalWalkActualClasses31
import HigherReconstruction.DiagonalWalkRawRestriction31

/-! Strict full restriction on the genuine cohomology quotient, with
the literal original Cycle.restrict class readback. Mixed object
universes are retained; no quasi-isomorphism is asserted here. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower DiagonalEnriched
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {A : L.Embedding M}
variable (q : Total A)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000

def actualWalkPull31 (r : ℤ) : multilinearTerms31 M r →ₗ[k] multilinearTerms31 L r where
  toFun f := ⟨rawPull31 q r f.val, rawPull31_multilinear q f.val f.property⟩
  map_add' x y := Subtype.ext (map_add (rawPull31 q r) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (rawPull31 q r) c x.val)

theorem actualWalkPull31_comm (r : ℤ) (f : multilinearTerms31 M r) :
    multilinearDiff31 L r (actualWalkPull31 q r f) =
      actualWalkPull31 q (r+1) (multilinearDiff31 M r f) :=
  Subtype.ext (rawPull31_diff q f.val)

def actualWalkPullCycles31 (r : ℤ) :
    cycles (actualWalkHochschild31 M) r →ₗ[k] cycles (actualWalkHochschild31 L) r :=
  ((actualWalkPull31 q r).comp (cycles (actualWalkHochschild31 M) r).subtype).codRestrict
    (cycles (actualWalkHochschild31 L) r)
    (fun a => by
      change multilinearDiff31 L r (actualWalkPull31 q r a.val) = 0
      rw [actualWalkPull31_comm,show multilinearDiff31 M r a.val = 0 from a.property,map_zero])

theorem actualWalkPull31_boundary {r : ℤ} (a : multilinearTerms31 M r)
    (ha : a ∈ boundaries (actualWalkHochschild31 M) r) :
    actualWalkPull31 q r a ∈ boundaries (actualWalkHochschild31 L) r := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, r=p+1 := ⟨r-1,by omega⟩
  obtain ⟨x,hx⟩ := (boundary_at a).mp ha
  change multilinearDiff31 M p x = a at hx
  exact (boundary_at _).mpr ⟨actualWalkPull31 q p x,
    (actualWalkPull31_comm q p x).trans (congrArg (actualWalkPull31 q (p+1)) hx)⟩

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

#print axioms actualWalkPull31_comm
#print axioms actualWalkPull31_boundary
#print axioms actualWalkPullH31
#print axioms actualWalkPullH31_literal
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
