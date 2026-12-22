import HigherReconstruction.D5NativeKMPrincipalOpen

/-! On the opposite chart, a point above either of the two base denominators
is already a point of the genuine overlap. Use the equations before
localizing at the chart coordinate, not their localized restatement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
open Polynomial (C X)
universe u
variable {K : Type u} [Field K]

private def rawScalar (k : K) (d : Side (Local.BaseRing k)) :
    Local.BaseRing k →+* Chart d :=
  (Ideal.Quotient.mk (relations d)).comp C

private theorem rawCoordinate₁ (k : K) (d : Side (Local.BaseRing k)) :
    rawScalar k d d.a = coord d * rawScalar k d d.b := by
  apply sub_eq_zero.mp
  let q : Polynomial (Local.BaseRing k) →+* Chart d := Ideal.Quotient.mk (relations d)
  change q (C d.a) - q X * q (C d.b) = 0
  rw [← map_mul,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem rawCoordinate₂ (k : K) (d : Side (Local.BaseRing k)) :
    coord d * rawScalar k d d.c + rawScalar k d d.e = 0 := by
  let q : Polynomial (Local.BaseRing k) →+* Chart d := Ideal.Quotient.mk (relations d)
  change q X * q (C d.c) + q (C d.e) = 0
  rw [← map_mul,← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem kmOpposite_aboveB_inOverlap (k : K) (d : Side (Local.BaseRing k)) :
    PrimeSpectrum.basicOpen ((chartCoeff k d.rev).hom d.b) ≤
      (overlapToChart k d.rev).opensRange := by
  rw [exact_principal_range k d.rev]
  intro p hp
  change rawScalar k d.rev d.b ∉ p.asIdeal at hp
  change coord d.rev ∉ p.asIdeal
  intro hu
  apply hp
  have h := rawCoordinate₁ k d.rev
  change rawScalar k d.rev d.b = coord d.rev * rawScalar k d.rev d.a at h
  rw [h]
  exact Ideal.mul_mem_right p.asIdeal _ hu

theorem kmOpposite_aboveC_inOverlap (k : K) (d : Side (Local.BaseRing k)) :
    PrimeSpectrum.basicOpen ((chartCoeff k d.rev).hom d.c) ≤
      (overlapToChart k d.rev).opensRange := by
  rw [exact_principal_range k d.rev]
  intro p hp
  change rawScalar k d.rev d.c ∉ p.asIdeal at hp
  change coord d.rev ∉ p.asIdeal
  intro hu
  apply hp
  have h := rawCoordinate₂ k d.rev
  change coord d.rev * rawScalar k d.rev d.e + rawScalar k d.rev d.c = 0 at h
  have h' : rawScalar k d.rev d.c = -(coord d.rev * rawScalar k d.rev d.e) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  rw [h']
  exact p.asIdeal.neg_mem (Ideal.mul_mem_right p.asIdeal _ hu)

theorem kmActualOpposite_noExtraPoints (k : K) (i : {a : K // a^2 = -1}) :
    let d := actual k i
    (PrimeSpectrum.basicOpen ((chartCoeff k d.rev).hom d.b) ≤
      (overlapToChart k d.rev).opensRange) ∧
    (PrimeSpectrum.basicOpen ((chartCoeff k d.rev).hom d.c) ≤
      (overlapToChart k d.rev).opensRange) :=
  ⟨kmOpposite_aboveB_inOverlap k (actual k i),kmOpposite_aboveC_inOverlap k (actual k i)⟩

#print axioms kmOpposite_aboveB_inOverlap
#print axioms kmOpposite_aboveC_inOverlap
#print axioms kmActualOpposite_noExtraPoints
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
