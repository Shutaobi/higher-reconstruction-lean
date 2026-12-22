import D5ActualAffineCBHRepDeltaGaugeCoordinateRead
import D5ActualAffineCBHRepDeltaGaugePoint
import D5ActualAffineCBHRepDeltaTestFromCoordinate
import D5ActualAffineCBHTraceRepGaugeSubalgebra

/-! The invariant condition is equality on the literal universal
representation/gauge pair, whose coordinate ring is the same
relative gauge presentation over the representation coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

universe u v
variable {R : Type u} [CommRing R] (lam : Option V → R)

abbrev GaugePairCoordinate := GaugeCoordinate (CoordinateRing lam)

local instance gaugePair_algebra : Algebra R (GaugePairCoordinate lam) :=
  Algebra.compHom (GaugePairCoordinate lam) (algebraMap R (CoordinateRing lam))

local instance gaugePair_tower : IsScalarTower R (CoordinateRing lam) (GaugePairCoordinate lam) :=
  IsScalarTower.of_algebraMap_eq' rfl

def gaugePairCoefficient : CoordinateRing lam →ₐ[R] GaugePairCoordinate lam :=
  (Algebra.ofId (CoordinateRing lam) (GaugePairCoordinate lam)).restrictScalars R

def gaugePairRepresentation : TestPoint lam (GaugePairCoordinate lam) :=
  testPointFromCoordinate (gaugePairCoefficient lam)

def gaugePairAction : CoordinateRing lam →ₐ[R] GaugePairCoordinate lam :=
  pointRead (gaugePoint (gaugePairRepresentation lam) (gaugeCoordinateUniversal (CoordinateRing lam)))

section
variable {S : Type v} [CommRing S] [Algebra R S] (x : TestPoint lam S) (g : BlockGauge S)

private def gaugePairTargetAlgebra : Algebra (CoordinateRing lam) S :=
  (pointRead x).toRingHom.toAlgebra

private theorem gaugePairTargetTower :
    letI := gaugePairTargetAlgebra lam x
    IsScalarTower R (CoordinateRing lam) S := by
  letI := gaugePairTargetAlgebra lam x
  exact IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r => ((pointRead x).commutes r).symm)

def gaugePairEvaluate : GaugePairCoordinate lam →ₐ[R] S :=
  letI := gaugePairTargetAlgebra lam x
  letI := gaugePairTargetTower lam x
  (gaugeCoordinateRead (R := CoordinateRing lam) g).restrictScalars R

theorem gaugePairEvaluate_coefficient (a : CoordinateRing lam) :
    gaugePairEvaluate lam x g (gaugePairCoefficient lam a) = pointRead x a := by
  letI := gaugePairTargetAlgebra lam x
  exact (gaugeCoordinateRead (R := CoordinateRing lam) g).commutes a

theorem gaugePairEvaluate_gauge (b : Bool) :
    (gaugePairEvaluate lam x g).toRingHom.mapMatrix (gaugeCoordinateMatrix (CoordinateRing lam) b) =
      gaugeTestMatrix g b := by
  letI := gaugePairTargetAlgebra lam x
  exact gaugeCoordinateRead_matrix (R := CoordinateRing lam) g b

theorem gaugePairEvaluate_arrow (a : Arrow) :
    (gaugePairEvaluate lam x g).toRingHom.mapMatrix ((gaugePairRepresentation lam).arrow a) = x.arrow a := by
  apply Matrix.ext
  intro i j
  calc
    _ = pointRead x (coordinateArrow lam a i j) := gaugePairEvaluate_coefficient lam x g _
    _ = _ := congrArg (fun M : Mat S => M i j) (pointRead_arrow x a)

theorem gaugePairEvaluate_action :
    (gaugePairEvaluate lam x g).comp (gaugePairAction lam) = pointRead (gaugePoint x g) := by
  let f := gaugePairEvaluate lam x g
  let xu := gaugePairRepresentation lam
  let gu := gaugeCoordinateUniversal (CoordinateRing lam)
  have hL : f.toRingHom.mapMatrix (gu.val : Mat (GaugePairCoordinate lam)) = (g.val : Mat S) :=
    gaugePairEvaluate_gauge lam x g false
  have hR : f.toRingHom.mapMatrix (((gu.val⁻¹ : (Mat (GaugePairCoordinate lam))ˣ) : Mat (GaugePairCoordinate lam))) =
      ((g.val⁻¹ : (Mat S)ˣ) : Mat S) :=
    gaugePairEvaluate_gauge lam x g true
  apply coordinateHom_ext_on_actual_arrows
  intro a
  calc
    _ = f.toRingHom.mapMatrix
        ((pointRead (gaugePoint xu gu)).toRingHom.mapMatrix (coordinateArrow lam a)) := by
      apply Matrix.ext
      intro i j
      rfl
    _ = f.toRingHom.mapMatrix ((gaugePoint xu gu).arrow a) :=
      congrArg f.toRingHom.mapMatrix (pointRead_arrow (gaugePoint xu gu) a)
    _ = (gaugePoint x g).arrow a := by
      rw [gaugePoint_arrow, gaugePoint_arrow, deltaConjHom_apply, deltaConjHom_apply,
        map_mul, map_mul, hL, gaugePairEvaluate_arrow, hR]
    _ = _ := (pointRead_arrow (gaugePoint x g) a).symm

end

theorem gaugeInvariant_iff_universal_pair (z : CoordinateRing lam) :
    z ∈ gaugeInvariantSubalgebra lam ↔ gaugePairAction lam z = gaugePairCoefficient lam z := by
  constructor
  · intro h
    have h' := h (GaugePairCoordinate lam) (gaugePairRepresentation lam)
      (gaugeCoordinateUniversal (CoordinateRing lam))
    exact h'.trans (AlgHom.congr_fun (pointRead_fromCoordinate (gaugePairCoefficient lam)) z)
  · intro h S instS algS x g
    calc
      _ = gaugePairEvaluate lam x g (gaugePairAction lam z) :=
        (AlgHom.congr_fun (gaugePairEvaluate_action lam x g) z).symm
      _ = gaugePairEvaluate lam x g (gaugePairCoefficient lam z) :=
        congrArg (gaugePairEvaluate lam x g) h
      _ = _ := gaugePairEvaluate_coefficient lam x g z

theorem gaugeInvariant_test_of_any_universe {S : Type v} [CommRing S] [Algebra R S]
    (z : CoordinateRing lam) (hz : z ∈ gaugeInvariantSubalgebra lam)
    (x : TestPoint lam S) (g : BlockGauge S) :
    pointRead (gaugePoint x g) z = pointRead x z := by
  have h := (gaugeInvariant_iff_universal_pair lam z).mp hz
  let f := gaugePairEvaluate lam x g
  calc
    _ = f (gaugePairAction lam z) := (AlgHom.congr_fun (gaugePairEvaluate_action lam x g) z).symm
    _ = f (gaugePairCoefficient lam z) := congrArg f h
    _ = _ := gaugePairEvaluate_coefficient lam x g z

#print axioms gaugePairEvaluate_coefficient
#print axioms gaugePairEvaluate_action
#print axioms gaugeInvariant_iff_universal_pair
#print axioms gaugeInvariant_test_of_any_universe
end UniversalDelta
