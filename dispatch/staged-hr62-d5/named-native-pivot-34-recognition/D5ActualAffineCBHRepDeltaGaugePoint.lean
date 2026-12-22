import D5ActualAffineCBHRepDeltaGaugeConj
import D5ActualAffineCBHRepDeltaMomentRingHom
import D5ActualAffineCBHRepDeltaTestPoint

/-! Literal conjugation by an invertible δ block matrix acts on the
same fixed-projector test scheme, including arbitrary nonreduced
commutative algebras over the base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u v
variable {R : Type u} [CommRing R] {lam : Option V → R}
variable {S : Type v} [CommRing S] [Algebra R S]
variable (x : TestPoint lam S) (g : BlockGauge S)

def gaugePoint : TestPoint lam S where
  arrow a := deltaConjHom (R := S) g.val (x.arrow a)
  block a := by
    let f : Mat S →ₐ[S] Mat S := deltaConjHom g.val
    change Block a.sourceVertex a.targetVertex (f (x.arrow a))
    have hs : f (E S a.sourceVertex) = E S a.sourceVertex :=
      deltaConjHom_fixes (R := S) g.val _ (g.property a.sourceVertex)
    have ht : f (E S a.targetVertex) = E S a.targetVertex :=
      deltaConjHom_fixes (R := S) g.val _ (g.property a.targetVertex)
    constructor
    · simpa only [map_mul, hs] using congrArg f (x.block a).1
    · simpa only [map_mul, ht] using congrArg f (x.block a).2
  moment v := by
    let f : Mat S →ₐ[S] Mat S := deltaConjHom g.val
    change momentForm (fun a => f (x.arrow a)) v = algebraMap R S (lam v) • E S v
    have he : f (E S v) = E S v := deltaConjHom_fixes (R := S) g.val _ (g.property v)
    calc
      _ = f (momentForm x.arrow v) := (momentForm_ringHom f.toRingHom x.arrow v).symm
      _ = f (algebraMap R S (lam v) • E S v) := congrArg f (x.moment v)
      _ = _ := by rw [map_smul, he]

theorem gaugePoint_arrow (a : Arrow) :
    (gaugePoint x g).arrow a = deltaConjHom (R := R) g.val (x.arrow a) :=
  rfl

#print axioms gaugePoint
#print axioms gaugePoint_arrow
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
