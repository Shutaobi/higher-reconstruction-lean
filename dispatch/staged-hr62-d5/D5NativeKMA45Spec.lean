import D5GeoKMAdjacent45ResidualOverlap
import D5NativeRatioPairSpec

/-! Both maps of the actual A₄/A₅ localized ratio ring's common Spec. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

def a45SpecLeft :=
  ratioPairLeft (fourthPivotQ c i) (fifthPivotP c i) (actual_adjacent45_overlap c i)
def a45SpecRight := ratioSpecAway (fifthPivotP c i)

instance a45SpecLeft_isOpenImmersion : IsOpenImmersion (a45SpecLeft c i) :=
  ratioPairLeft_isOpenImmersion _ _ _
instance a45SpecRight_isOpenImmersion : IsOpenImmersion (a45SpecRight c i) :=
  ratioSpecAway_isOpenImmersion _

theorem a45Spec_principal_ranges :
    (a45SpecLeft c i).opensRange = PrimeSpectrum.basicOpen (fourthPivotQ c i) ∧
      (a45SpecRight c i).opensRange = PrimeSpectrum.basicOpen (fifthPivotP c i) :=
  ⟨ratioPairLeft_range _ _ _, ratioSpecAway_range _⟩

theorem a45Spec_same_head :
    a45SpecLeft c i ≫ ratioSpecMap (fourthPivotScalar c i) =
      a45SpecRight c i ≫ ratioSpecMap (a45Scalar5 c i) :=
  ratioPair_sameBase (fourthPivotQ c i) (fifthPivotP c i) (actual_adjacent45_overlap c i)
    (fourthPivotScalar c i) (a45Scalar5 c i) (fun x => (actual_adjacent45_scalars c i x).1)

#print axioms a45SpecLeft_isOpenImmersion
#print axioms a45SpecRight_isOpenImmersion
#print axioms a45Spec_principal_ranges
#print axioms a45Spec_same_head

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
