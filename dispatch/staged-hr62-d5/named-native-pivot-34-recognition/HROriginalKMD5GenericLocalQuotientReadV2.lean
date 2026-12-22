import HROriginalKMD5GenericTargetQuotientLocalization

/-! The actual quotient from the ambient generic local ring to the
original hypersurface generic local ring. Its kernel is the localized
original equation, and the map carries the actual maximal ideal onto
the actual maximal ideal. These are the hypotheses of completion
exactness, not assertions about a different quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular HROriginalKMTargetSingularAxis
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def actualD5GenericLocalQuotientRead :
    OriginalD5AmbientGenericLocal c →+* OriginalD5TargetGenericLocal c := by
  letI := originalD5GenericQuotientAlgebra c
  exact (actualD5GenericTargetLocalizationEquiv c).toRingEquiv.toRingHom.comp
    (Ideal.Quotient.mk (originalD5LocalizedEquationIdeal c))

theorem actualD5GenericLocalQuotientRead_surjective :
    Function.Surjective (actualD5GenericLocalQuotientRead c) := by
  letI := originalD5GenericQuotientAlgebra c
  exact (actualD5GenericTargetLocalizationEquiv c).surjective.comp Ideal.Quotient.mk_surjective

theorem actualD5GenericLocalQuotientRead_ker :
    RingHom.ker (actualD5GenericLocalQuotientRead c) = originalD5LocalizedEquationIdeal c := by
  letI := originalD5GenericQuotientAlgebra c
  let e := actualD5GenericTargetLocalizationEquiv c
  ext x
  change e (Ideal.Quotient.mk (originalD5LocalizedEquationIdeal c) x) = 0 ↔
    x ∈ originalD5LocalizedEquationIdeal c
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

theorem actualD5GenericLocalQuotientRead_on_original (f : S K) :
    actualD5GenericLocalQuotientRead c (algebraMap (S K) (OriginalD5AmbientGenericLocal c) f) =
      algebraMap (Local.BaseRing c) (OriginalD5TargetGenericLocal c) (actualD5TargetQuotient c f) :=
  actualD5GenericTargetLocalizationEquiv_read c f

theorem actualD5GenericLocalQuotientRead_map_maximal :
    Ideal.map (actualD5GenericLocalQuotientRead c)
      (IsLocalRing.maximalIdeal (OriginalD5AmbientGenericLocal c)) =
      IsLocalRing.maximalIdeal (OriginalD5TargetGenericLocal c) := by
  let f := actualD5GenericLocalQuotientRead c
  let m := IsLocalRing.maximalIdeal (OriginalD5TargetGenericLocal c)
  have hf := actualD5GenericLocalQuotientRead_surjective c
  have hm : (Ideal.comap f m).IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  change Ideal.map f (IsLocalRing.maximalIdeal (OriginalD5AmbientGenericLocal c)) = m
  rw [← IsLocalRing.eq_maximalIdeal hm, Ideal.map_comap_of_surjective f hf]

#print axioms actualD5GenericLocalQuotientRead_surjective
#print axioms actualD5GenericLocalQuotientRead_ker
#print axioms actualD5GenericLocalQuotientRead_on_original
#print axioms actualD5GenericLocalQuotientRead_map_maximal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
