import D5ActualWallPrincipalConormalEquiv

/-! Read the very same conormal class: the difference of actual
representatives as a multiple of r² disappears in I/I². -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R]

theorem actualWallPrincipalConormal_class_change
    (r : R) (g : actualWallPrincipalIdeal r) (s z : R)
    (h : (g:R) - s*r = z*r^2) :
    (Submodule.Quotient.mk g : ActualWallPrincipalConormal r) =
      s • Submodule.Quotient.mk (actualWallPrincipalGenerator r) := by
  change (Submodule.Quotient.mk g : ActualWallPrincipalConormal r) =
    Submodule.Quotient.mk (s • actualWallPrincipalGenerator r)
  apply (Submodule.Quotient.eq (actualWallPrincipalSquare r)).mpr
  change ((g:R) - s*r) ∈ (actualWallPrincipalIdeal r)^2
  rw [h, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton'.mpr ⟨z, rfl⟩

#print axioms actualWallPrincipalConormal_class_change
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
