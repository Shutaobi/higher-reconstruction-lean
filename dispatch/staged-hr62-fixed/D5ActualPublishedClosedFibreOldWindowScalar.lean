import D5ActualPublishedClosedFibreOldWindows

/-! The actual structure-sheaf scalar maps for pulling back one
old U to the six affine windows of the nonreduced origin fibre.
They are the original scheme arrow's maps, with its already
identified inverse-image opens, and commute with the literal
finite-face restrictions. No replacement coefficient bundle
or cohomology is chosen. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre

open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualOldKappaFiniteWindow_le {I J : Finset (Option (Fin 5))} (h : I ⊆ J) :
    actualOldKappaFiniteWindow K J ≤ actualOldKappaFiniteWindow K I := by
  unfold actualOldKappaFiniteWindow
  exact Finset.le_inf fun a ha => Finset.inf_le (h ha)

variable (c i : K) (hi : i ^ 2 = -1)

theorem actualPublishedKappaFiniteWindow_le {I J : Finset (Option (Fin 5))} (h : I ⊆ J) :
    publishedClosedFibreFiniteOpen K c i hi J ≤ publishedClosedFibreFiniteOpen K c i hi I := by
  unfold publishedClosedFibreFiniteOpen
  exact Finset.le_inf fun a ha => Finset.inf_le (h ha)

def actualKappaOriginalOldWindowScalar (I : Finset (Option (Fin 5))) :
    Γ(independentOldRawScheme K, actualOldKappaFiniteWindow K I) ⟶
      Γ(publishedCompletedFieldFibre K c i hi (residue c), publishedClosedFibreFiniteOpen K c i hi I) :=
  (actualCompletedKappaToIndependentOld K c i hi).appLE
    (actualOldKappaFiniteWindow K I) (publishedClosedFibreFiniteOpen K c i hi I)
    (actualPublishedKappaFiniteWindow_originalOld K c i hi I).le

theorem actualKappaOriginalOldWindowScalar_restrict
    {I J : Finset (Option (Fin 5))} (h : I ⊆ J) :
    (independentOldRawScheme K).presheaf.map (homOfLE (actualOldKappaFiniteWindow_le K h)).op ≫
        actualKappaOriginalOldWindowScalar K c i hi J =
      actualKappaOriginalOldWindowScalar K c i hi I ≫
        (publishedCompletedFieldFibre K c i hi (residue c)).presheaf.map
          (homOfLE (actualPublishedKappaFiniteWindow_le K c i hi h)).op := by
  simp only [actualKappaOriginalOldWindowScalar, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem actualKappaOriginalOldWindowScalar_one (I : Finset (Option (Fin 5))) :
    (actualKappaOriginalOldWindowScalar K c i hi I).hom 1 = 1 :=
  (actualKappaOriginalOldWindowScalar K c i hi I).hom.map_one

#print axioms actualKappaOriginalOldWindowScalar_restrict
#print axioms actualKappaOriginalOldWindowScalar_one

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
