import HigherReconstruction.DiagonalWalkActualHochschild31
import HigherReconstruction.DiagonalWalkRawRestriction31

/-! Actual strict restriction on the complete native cochain complex.
The differential and genuine boundary commute before any class quotient. -/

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
  obtain ⟨x,hx⟩ := (boundary_at (D:=actualWalkHochschild31 M) (n:=p) a).mp ha
  change multilinearDiff31 M p x = a at hx
  exact (boundary_at (D:=actualWalkHochschild31 L) (n:=p) (actualWalkPull31 q (p+1) a)).mpr
    ⟨actualWalkPull31 q p x,
    (actualWalkPull31_comm q p x).trans (congrArg (actualWalkPull31 q (p+1)) hx)⟩

#print axioms actualWalkPull31
#print axioms actualWalkPull31_comm
#print axioms actualWalkPullCycles31
#print axioms actualWalkPull31_boundary
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
