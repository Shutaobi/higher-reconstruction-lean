import HROriginalKMOriginalWireArcScalarSquare
import HigherReconstruction.D5GeoCompletedChartCoordinates

/-! Read all three original manuscript variables on the actual K–M
wire surface. Their arc reads use the genuine sign and factor i of the
fixed coordinates. This provides the original ambient action, not a
substitute after completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open GenericDoubleRoot Weyl Singular ChartLift
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K

def originalWireManuscriptVar (i : K) : Coord → W₀
  | .x => -(originalBToSurface K (MvPolynomial.C i)) * wireXBar K
  | .y => -wireZBar K
  | .z => -wireYBar K

def originalWireFromManuscriptAmbient (i : K) : Ambient K →+* W₀ :=
  MvPolynomial.eval₂Hom (originalBToSurface K) (originalWireManuscriptVar i)

theorem originalWireFromManuscriptAmbient_coeff (i : K) (b : Cartan K) :
    originalWireFromManuscriptAmbient i (MvPolynomial.C b) = originalBToSurface K b :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalWireManuscriptVar_reads_arc (c i : K) (hi : i ^ 2 = -1) (j : Coord) :
    wireToAffineArc c i hi (originalWireManuscriptVar i j) = affineArcVar c j := by
  let f : W₀ →+* Surface c := wireToAffineArc c i hi
  have negRead (a : W₀) : f (-a) = -f a := map_neg f a
  have mulRead (a b : W₀) : f (a * b) = f a * f b := f.map_mul a b
  change f (originalWireManuscriptVar i j) = _
  cases j with
  | x =>
      have h : f (originalBToSurface K (MvPolynomial.C i)) =
          affineArcFromDisk c (PowerSeries.C i) :=
        (DFunLike.congr_fun (wireToAffineArc_reads_parameter c i hi) (MvPolynomial.C i)).trans
          (congrArg (affineArcFromDisk c) (parameter_C c i))
      simpa only [originalWireManuscriptVar, mulRead, negRead, h] using
        (affineArcVar_x_read c i hi).symm
  | y =>
      simpa only [originalWireManuscriptVar, negRead] using (affineArcVar_y_read c i hi).symm
  | z =>
      simpa only [originalWireManuscriptVar, negRead] using (affineArcVar_z_read c i hi).symm

theorem originalWireFromManuscriptAmbient_reads_arc (c i : K) (hi : i ^ 2 = -1) :
    (wireToAffineArc c i hi).comp (originalWireFromManuscriptAmbient i) = ChartLift.arc c := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply, originalWireFromManuscriptAmbient_coeff, ChartLift.arc_C c]
    exact DFunLike.congr_fun (wireToAffineArc_reads_parameter c i hi) b
  · intro j
    rw [RingHom.comp_apply, originalWireFromManuscriptAmbient, MvPolynomial.eval₂Hom_X', ChartLift.arc_X c]
    exact originalWireManuscriptVar_reads_arc c i hi j

#print axioms originalWireFromManuscriptAmbient_coeff
#print axioms originalWireManuscriptVar_reads_arc
#print axioms originalWireFromManuscriptAmbient_reads_arc
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
