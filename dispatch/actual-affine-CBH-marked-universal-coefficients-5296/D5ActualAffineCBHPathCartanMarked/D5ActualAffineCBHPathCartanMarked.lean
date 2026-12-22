import D5ActualAffineCBHPathPresentation
import D5ActualOriginalKMExtendedMoment

/-! Comparison with the project's existing affine-doubled orientation
record. The marked representation is constructed in the independent raw
word quotient with the exact Cartan coefficients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open Edge
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable {R : Type u} [CommRing R] (b : Weyl.Vec R)

def cartanMarked : Extended b (Pi (actualD5AffineMoment b)) where
  E := e (actualD5AffineMoment b)
  X := X (actualD5AffineMoment b)
  U := U (actualD5AffineMoment b)
  Z := Z (actualD5AffineMoment b)
  ortho := e_mul _
  source a := by
    simpa only [e, X, map_mul] using q_rel (actualD5AffineMoment b) (Relation.source a)
  target a := by
    simpa only [e, X, map_mul] using q_rel (actualD5AffineMoment b) (Relation.target a)
  sourceU := by
    simpa only [e, U, map_mul] using q_rel (actualD5AffineMoment b) Relation.sourceOut
  targetU := by
    simpa only [e, U, map_mul] using q_rel (actualD5AffineMoment b) Relation.targetOut
  sourceZ := by
    simpa only [e, Z, map_mul] using q_rel (actualD5AffineMoment b) Relation.sourceBack
  targetZ := by
    simpa only [e, Z, map_mul] using q_rel (actualD5AffineMoment b) Relation.targetBack
  extra := U_mul_Z _
  first := by
    simpa only [e, X, map_mul, map_smul] using q_rel (actualD5AffineMoment b) Relation.first
  second := by
    simpa only [e, X, U, Z, map_mul, map_sub, map_smul] using
      q_rel (actualD5AffineMoment b) Relation.second
  fork := by
    simpa only [e, X, map_mul, map_add, map_sub, map_smul] using
      q_rel (actualD5AffineMoment b) Relation.fork
  pos := by
    simpa only [e, X, map_mul, map_smul] using q_rel (actualD5AffineMoment b) Relation.pos
  neg := by
    simpa only [e, X, map_mul, map_smul] using q_rel (actualD5AffineMoment b) Relation.neg
  one := e_sum_one _

#print axioms cartanMarked
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
