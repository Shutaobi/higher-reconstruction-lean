import HigherReconstruction.D5NativeKMSpec

/-! Naturality of the actual O-section restrictions on both sides of the
two-chart overlap, and on its reciprocal identification, after restriction
to a common principal open of the original completed base. No claim about
the extension or localization of any module sheaf is included. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem appTop_principalFace_square {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ f.appLE U V h =
      f.appTop ≫ X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op := by
  have ht : f.appTop = f.appLE ⊤ ⊤ le_rfl :=
    (Scheme.Hom.appLE_eq_app f).symm
  rw [ht, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

end HigherReconstruction.D5ActualAffine

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]

abbrev kmChartBasePrincipalOpen (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) : (Spec (chartRing c d)).Opens :=
  PrimeSpectrum.basicOpen ((chartCoeff c d) s)

abbrev kmOverlapBasePrincipalOpen (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) : (Spec (overlapRing c d)).Opens :=
  PrimeSpectrum.basicOpen ((overlapCoeff c d) s)

theorem kmChartOverlap_basePrincipal_preimage (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    (overlapToChart c d) ⁻¹ᵁ (kmChartBasePrincipalOpen c d s) =
      kmOverlapBasePrincipalOpen c d s := by
  change TopologicalSpace.Opens.comap (PrimeSpectrum.comap (toOverlap c d).hom)
    (PrimeSpectrum.basicOpen ((chartCoeff c d) s)) =
      PrimeSpectrum.basicOpen ((toOverlap c d) ((chartCoeff c d) s))
  exact PrimeSpectrum.comap_basicOpen (toOverlap c d).hom ((chartCoeff c d) s)

def kmChartOverlap_basePrincipal_face (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    (Spec (chartRing c d)).presheaf.obj (op (kmChartBasePrincipalOpen c d s)) ⟶
      (Spec (overlapRing c d)).presheaf.obj (op (kmOverlapBasePrincipalOpen c d s)) :=
  (overlapToChart c d).appLE _ _ (kmChartOverlap_basePrincipal_preimage c d s).ge

theorem kmChartOverlap_basePrincipal_natural (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    (Spec (chartRing c d)).presheaf.map
        (homOfLE (show kmChartBasePrincipalOpen c d s ≤ ⊤ from le_top)).op ≫
      kmChartOverlap_basePrincipal_face c d s =
    (overlapToChart c d).appTop ≫ (Spec (overlapRing c d)).presheaf.map
        (homOfLE (show kmOverlapBasePrincipalOpen c d s ≤ ⊤ from le_top)).op :=
  appTop_principalFace_square (overlapToChart c d) _ _
    (kmChartOverlap_basePrincipal_preimage c d s).ge

theorem kmReciprocal_basePrincipal_preimage (c : K) (i : {k : K // k ^ 2 = -1})
    (s : Local.BaseRing c) :
    (actualOverlapSpecIso c i).hom ⁻¹ᵁ (kmOverlapBasePrincipalOpen c (actual c i) s) =
      kmOverlapBasePrincipalOpen c (actual c i).rev s := by
  have hs : (actualOverlapRingIso c i).hom ((overlapCoeff c (actual c i)) s) =
      (overlapCoeff c (actual c i).rev) s := by
    change actualOverlap c i (coeff (actual c i) s) = coeff (actual c i).rev s
    exact actualOverlap_coeff c i s
  change TopologicalSpace.Opens.comap (PrimeSpectrum.comap (actualOverlapRingIso c i).hom.hom)
    (PrimeSpectrum.basicOpen ((overlapCoeff c (actual c i)) s)) =
      PrimeSpectrum.basicOpen ((overlapCoeff c (actual c i).rev) s)
  exact (PrimeSpectrum.comap_basicOpen _ _).trans (congrArg PrimeSpectrum.basicOpen hs)

def kmReciprocal_basePrincipal_face (c : K) (i : {k : K // k ^ 2 = -1})
    (s : Local.BaseRing c) :
    (Spec (overlapRing c (actual c i))).presheaf.obj (op (kmOverlapBasePrincipalOpen c (actual c i) s)) ⟶
      (Spec (overlapRing c (actual c i).rev)).presheaf.obj
        (op (kmOverlapBasePrincipalOpen c (actual c i).rev s)) :=
  (actualOverlapSpecIso c i).hom.appLE _ _ (kmReciprocal_basePrincipal_preimage c i s).ge

theorem kmReciprocal_basePrincipal_natural (c : K) (i : {k : K // k ^ 2 = -1})
    (s : Local.BaseRing c) :
    (Spec (overlapRing c (actual c i))).presheaf.map
      (homOfLE (show kmOverlapBasePrincipalOpen c (actual c i) s ≤ ⊤ from le_top)).op ≫
      kmReciprocal_basePrincipal_face c i s =
    (actualOverlapSpecIso c i).hom.appTop ≫
      (Spec (overlapRing c (actual c i).rev)).presheaf.map
        (homOfLE (show kmOverlapBasePrincipalOpen c (actual c i).rev s ≤ ⊤ from le_top)).op :=
  appTop_principalFace_square (actualOverlapSpecIso c i).hom _ _
    (kmReciprocal_basePrincipal_preimage c i s).ge

#print axioms kmChartOverlap_basePrincipal_preimage
#print axioms kmChartOverlap_basePrincipal_natural
#print axioms kmReciprocal_basePrincipal_preimage
#print axioms kmReciprocal_basePrincipal_natural

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
