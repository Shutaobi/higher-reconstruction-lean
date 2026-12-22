import D5GeoKMW4ActualProjectiveFactors
import D5NativeP1StandardRing

/-!
The actual standard projective charts beneath W4, over the same old v=1
affine base, preserving the original choices of homogeneous denominator.
This is the affine/open-immersion leg of the ambient product, not a
definition or comparison of the completed resolution.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
open AlgebraicGeometry CategoryTheory
open P1Coordinates
universe u
variable (K : Type u) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev w4OneAffineFactor : Scheme.{u} :=
  Spec (CommRingCat.of (AffineLinePoly (OldVChart K)))

private theorem w4ProjectiveFactorDen_degree (j : W4ProjectiveRatio) :
    (MvPolynomial.X (w4ProjDenominator j) : w4ProjPoly K) ∈ w4ProjGrade K 1 :=
  MvPolynomial.isHomogeneous_X (OldVChart K) (w4ProjDenominator j)

private def w4ProjectiveFactorCoordIso (j : W4ProjectiveRatio) :
    w4OneAffineFactor K ≅ Spec (CommRingCat.of
      (DegreeZeroAway (OldVChart K) (w4ProjDenominator j))) :=
  Scheme.Spec.mapIso (standardP1ChartRing (OldVChart K) (w4ProjDenominator j)).toCommRingCatIso.op

def w4OneProjectiveStandardChart (j : W4ProjectiveRatio) :
    w4OneAffineFactor K ⟶ w4OriginalP1 K :=
  (w4ProjectiveFactorCoordIso K j).hom ≫ Proj.awayι (w4ProjGrade K)
    (MvPolynomial.X (w4ProjDenominator j)) (w4ProjectiveFactorDen_degree K j)
    (by decide : 0 < (1 : ℕ))

instance w4OneProjectiveStandardChart_open (j : W4ProjectiveRatio) :
    IsOpenImmersion (w4OneProjectiveStandardChart K j) := by
  unfold w4OneProjectiveStandardChart
  infer_instance

theorem w4OneProjectiveStandardChart_range (j : W4ProjectiveRatio) :
    (w4OneProjectiveStandardChart K j).opensRange = w4ProjectiveFactorOpen K j := by
  rw [w4OneProjectiveStandardChart, Scheme.Hom.opensRange_comp_of_isIso,
    Proj.opensRange_awayι]
  rfl

def w4ProjectiveFactorToOld : w4OriginalP1 K ⟶ Spec (CommRingCat.of (OldVChart K)) :=
  Proj.toSpecZero (w4ProjGrade K) ≫
    Spec.map (CommRingCat.ofHom (coeffAtDegreeZero (OldVChart K)))

def w4OneAffineFactorToOld : w4OneAffineFactor K ⟶ Spec (CommRingCat.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.C : OldVChart K →+* AffineLinePoly (OldVChart K)))

theorem w4OneProjectiveStandardChart_over_old (j : W4ProjectiveRatio) :
    w4OneProjectiveStandardChart K j ≫ w4ProjectiveFactorToOld K = w4OneAffineFactorToOld K := by
  unfold w4OneProjectiveStandardChart w4ProjectiveFactorToOld w4OneAffineFactorToOld
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  change Spec.map (CommRingCat.ofHom
    (standardP1ChartRing (OldVChart K) (w4ProjDenominator j)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.fromZeroRingHom (w4ProjGrade K)
          (Submonoid.powers (MvPolynomial.X (w4ProjDenominator j))))) ≫
      Spec.map (CommRingCat.ofHom (coeffAtDegreeZero (OldVChart K))) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext a
  exact standardP1ChartRing_const (OldVChart K) (w4ProjDenominator j) a

#print axioms w4OneProjectiveStandardChart_open
#print axioms w4OneProjectiveStandardChart_range
#print axioms w4OneProjectiveStandardChart_over_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
