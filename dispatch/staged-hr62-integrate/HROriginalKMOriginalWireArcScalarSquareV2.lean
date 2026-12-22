import HROriginalKMOriginalWireArcEquation
import HROriginalKMOriginalCartanBase
import HROriginalKMActualArcAndCompletionMaps

/-!
The original wire surface and the actual affine contraction target
have identical marked coefficients along the actual arc. The three
inverse coordinate readbacks are explicit on the target quotient.
This is a commuting square of specified Scheme maps, not yet its
affine pushout or pullback universal property.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcScalarSquare

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMActualArcAndCompletionMaps
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]

def affineArcFromDisk (c : K) : Base K →+* Surface c :=
  (Ideal.Quotient.mk (equation c)).comp MvPolynomial.C

theorem wireArcCoeff_reads_parameter (c : K) :
    (wireArcCoeff c).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom =
      (MvPolynomial.C : Base K →+* Poly K).comp (parameter c) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change wireArcCoeff c (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a)) =
      MvPolynomial.C (parameter c (MvPolynomial.C a))
    simp only [MvPolynomial.rename_C, wireArcCoeff, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, parameter_C]
  · intro j
    change wireArcCoeff c (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)) =
      MvPolynomial.C (parameter c (MvPolynomial.X j))
    rw [MvPolynomial.rename_X]
    exact (wireArcCoeff_root c j).trans (congrArg MvPolynomial.C (parameter_X c j).symm)

theorem wireToAffineArc_reads_parameter (c i : K) (hi : i ^ 2 = -1) :
    (wireToAffineArc c i hi).comp (originalBToSurface K) = (affineArcFromDisk c).comp (parameter c) := by
  apply RingHom.ext
  intro b
  change wireToAffineArc c i hi
    (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)
      (MvPolynomial.C ((MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom b))) =
      Ideal.Quotient.mk (equation c) (MvPolynomial.C (parameter c b))
  rw [wireToAffineArc_mk, wireArcRaw_C]
  exact congrArg (Ideal.Quotient.mk (equation c)) (DFunLike.congr_fun (wireArcCoeff_reads_parameter c) b)

theorem wireToAffineArc_Spec_square (c i : K) (hi : i ^ 2 = -1) :
    Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)) ≫ Spec.map (CommRingCat.ofHom (originalBToSurface K)) =
      Spec.map (CommRingCat.ofHom (affineArcFromDisk c)) ≫ originalArcSpec c := by
  simp only [originalArcSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, wireToAffineArc_reads_parameter]

def wireXBar (K : Type u) [Field K] : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (KMOverlap.UniversalSixth.HROriginalWireBase.x K)
def wireYBar (K : Type u) [Field K] : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (KMOverlap.UniversalSixth.HROriginalWireBase.y K)
def wireZBar (K : Type u) [Field K] : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (MvPolynomial.C (KMOverlap.UniversalSixth.HROriginalWireBase.z K))

def affineArcVar (c : K) (j : Coord) : Surface c :=
  Ideal.Quotient.mk (equation c) (MvPolynomial.X j)

theorem affineArcVar_y_read (c i : K) (hi : i ^ 2 = -1) :
    affineArcVar c Coord.y = -wireToAffineArc c i hi (wireZBar K) := by
  simp only [wireZBar, wireToAffineArc_mk, wireArcRaw_C, wireArcCoeff_z, map_neg, neg_neg, affineArcVar]

theorem affineArcVar_z_read (c i : K) (hi : i ^ 2 = -1) :
    affineArcVar c Coord.z = -wireToAffineArc c i hi (wireYBar K) := by
  simp only [wireYBar, wireToAffineArc_mk, wireArcRaw_Y, map_neg, neg_neg, affineArcVar]

theorem affineArcVar_x_read (c i : K) (hi : i ^ 2 = -1) :
    affineArcVar c Coord.x = -(affineArcFromDisk c (PowerSeries.C i)) * wireToAffineArc c i hi (wireXBar K) := by
  let k := affineArcFromDisk c (PowerSeries.C i)
  let x := affineArcVar c Coord.x
  have hk : k ^ 2 = -1 := by
    change affineArcFromDisk c (PowerSeries.C i) ^ 2 = -1
    rw [← map_pow, ← map_pow, hi, map_neg, map_one, map_neg, map_one]
  rw [wireXBar, wireToAffineArc_mk, wireArcRaw_X, map_mul]
  change x = -k * (k * x)
  rw [← mul_assoc, neg_mul, ← pow_two, hk, neg_neg, one_mul]

#print axioms wireArcCoeff_reads_parameter
#print axioms wireToAffineArc_reads_parameter
#print axioms wireToAffineArc_Spec_square
#print axioms affineArcVar_y_read
#print axioms affineArcVar_z_read
#print axioms affineArcVar_x_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcScalarSquare
