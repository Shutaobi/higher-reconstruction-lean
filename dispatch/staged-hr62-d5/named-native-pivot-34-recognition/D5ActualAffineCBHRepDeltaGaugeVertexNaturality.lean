import D5ActualAffineCBHRepDeltaGaugeVertexUnits
import D5ActualAffineCBHRepDeltaMatrixNaturality

/-! The gauge identification is natural in the commutative test
ring, which is essential for using it in a scheme test. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

def blockGaugeMap (f : R →+* S) (g : BlockGauge R) : BlockGauge S := by
  let m : Mat R →+* Mat S := f.mapMatrix
  refine ⟨Units.map m.toMonoidHom g.val, ?_⟩
  intro i
  have h := congrArg m (g.property i)
  simpa only [m, map_mul, map_E] using h

def deltaVertexUnitsMap (f : R →+* S) (g : DeltaVertexUnits R) : DeltaVertexUnits S :=
  fun i => Units.map f.mapMatrix.toMonoidHom (g i)

theorem blockGaugeVertexUnits_natural (f : R →+* S) (g : BlockGauge R) :
    blockGaugeEquivVertexUnits (blockGaugeMap f g) =
      deltaVertexUnitsMap f (blockGaugeEquivVertexUnits g) := by
  funext i
  apply Units.ext
  apply Matrix.ext
  intro j k
  rfl

#print axioms blockGaugeMap
#print axioms blockGaugeVertexUnits_natural
end UniversalDelta
