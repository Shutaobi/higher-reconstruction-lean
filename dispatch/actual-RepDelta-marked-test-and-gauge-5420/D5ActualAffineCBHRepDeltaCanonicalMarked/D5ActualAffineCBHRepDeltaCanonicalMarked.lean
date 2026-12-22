import D5ActualAffineCBHRepDeltaCanonicalMatrix
import D5ActualOriginalKMExtendedMoment

/-! The canonical δ-matrices give the original Extended diagram
over the actual trace coefficient algebra, preserving every sign
and actual extending projector. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open Edge
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
variable {R : Type u} [CommRing R]

theorem matrix_smul_algebraMap {S : Type v} [CommRing S] [Algebra R S] (r : R) (M : Mat S) :
    (algebraMap R S r) • M = r • M := by
  apply Matrix.ext
  intro i j
  change algebraMap R S r * M i j = r • M i j
  exact (Algebra.smul_def r (M i j)).symm

variable {lam : Option V → R} (b : Weyl.Vec R)

private theorem moment_original_scalar (h : lam = actualD5AffineMoment b) (v : Option V) :
    momentForm (coordinateArrow lam) v = actualD5AffineMoment b v • E (CoordinateRing lam) v := by
  have hm := coordinateMoment lam v
  rw [congrFun h v, matrix_smul_algebraMap] at hm
  exact hm

def coordinateMarked (h : lam = actualD5AffineMoment b) : Extended b (Mat (CoordinateRing lam)) where
  E := E (CoordinateRing lam)
  X a := coordinateArrow lam (.finite a)
  U := coordinateArrow lam .out
  Z := coordinateArrow lam .back
  ortho := DeltaMatrices.ortho (CoordinateRing lam)
  source a := (coordinateArrow_block lam (.finite a)).1
  target a := (coordinateArrow_block lam (.finite a)).2
  sourceU := (coordinateArrow_block lam .out).1
  targetU := (coordinateArrow_block lam .out).2
  sourceZ := (coordinateArrow_block lam .back).1
  targetZ := (coordinateArrow_block lam .back).2
  extra := moment_original_scalar b h none
  first := moment_original_scalar b h (some 0)
  second := moment_original_scalar b h (some 1)
  fork := moment_original_scalar b h (some 2)
  pos := by
    have hm := moment_original_scalar b h (some 3)
    change -(coordinateArrow lam (.finite qplus) * coordinateArrow lam (.finite Edge.plus)) =
      (b 3 - b 4) • E (CoordinateRing lam) (some 3) at hm
    simpa only [neg_neg, neg_smul] using congrArg (fun M : Mat (CoordinateRing lam) => -M) hm
  neg := by
    have hm := moment_original_scalar b h (some 4)
    change -(coordinateArrow lam (.finite qminus) * coordinateArrow lam (.finite Edge.minus)) =
      (b 3 + b 4) • E (CoordinateRing lam) (some 4) at hm
    simpa only [neg_neg, neg_smul] using congrArg (fun M : Mat (CoordinateRing lam) => -M) hm
  one := DeltaMatrices.vertexUnit (CoordinateRing lam)

theorem coordinateMarked_E (h : lam = actualD5AffineMoment b) (v : Option V) : (coordinateMarked b h).E v = E (CoordinateRing lam) v :=
  rfl

#print axioms matrix_smul_algebraMap
#print axioms coordinateMarked
#print axioms coordinateMarked_E
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
