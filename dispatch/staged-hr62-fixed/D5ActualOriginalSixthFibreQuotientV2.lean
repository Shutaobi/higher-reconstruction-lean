import D5ActualOriginalSixthFibrePolynomialSurj
import D5ActualOriginalSixthArcPolynomialWireZ

/-! The actual sixth geometric-fibre chart is a quotient of an open
of the two-variable polynomial ring by the literal equation fixing
the original wire Ẑ. Thus the geometric sixth fibre lies in a
principal open of the line over the same residue field. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalArcChartCompletedRings HROriginalChartFieldFibre
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

def originalSixthFibreFixedZ : F :=
  ρ (morphism c (wireToAffineArc c i hi (originalWireZMark K)))

private theorem originalSixthFibrePolynomial_Z_scalar :
    originalSixthFibrePolynomialToFibre c i hi ρ
      (algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ) (MvPolynomial.X true)) =
    originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi ρ (originalSixthFibreFixedZ c i hi ρ) := by
  let q := originalSixthSurfaceScalar K
  let z := originalWireZMark K
  let e := originalArcSixthPolynomialEquiv K c
  have he : e.symm (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
      (MvPolynomial.X true)) = chartToFirstArcTensor c q (q z) :=
    (congrArg e.symm (originalArcSixthPolynomial_reads_wireZ K c)).symm.trans
      (e.symm_apply_apply (chartToFirstArcTensor c q (q z)))
  have hl : originalSixthFibreArcPolyRead c ρ
      (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c) (MvPolynomial.X true)) =
      algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ) (MvPolynomial.X true) := by
    have h := localizeAlong_read (originalSixthFibrePolynomialSpecialize c ρ) (originalSixthArcPuH K c)
      (MvPolynomial.X true : OriginalSixthArcPolynomial K)
    have u : originalSixthFibrePolynomialSpecialize c ρ (MvPolynomial.X true) = MvPolynomial.X true :=
      MvPolynomial.map_X (originalSixthFibreDiskScalar c ρ) true
    exact h.trans (congrArg (algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ)) u)
  have hz : affineTargetToFirstArc c q i hi (wireToAffineArc c i hi z) =
      chartToFirstArcTensor c q (q z) := DFunLike.congr_fun (affineTargetToFirstArc_reads_wire c q i hi) z
  have hw : originalChartFieldFibre_scalar c q i hi ρ (ρ (morphism c (wireToAffineArc c i hi z))) =
      originalChartFieldFibre_arc c q i hi ρ (affineTargetToFirstArc c q i hi (wireToAffineArc c i hi z)) :=
    congrArg (fun h : CommRingCat.of (Surface c) ⟶ CommRingCat.of (ActualOriginalSixthFibreRing c i hi ρ) =>
      h.hom (wireToAffineArc c i hi z)) (originalChartFieldFibre_isPushout c q i hi ρ).w
  rw [← hl, originalSixthFibrePolynomialToFibre_reads_arc]
  change originalChartFieldFibre_arc c q i hi ρ
    (e.symm (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
      (MvPolynomial.X true))) = originalChartFieldFibre_scalar c q i hi ρ (originalSixthFibreFixedZ c i hi ρ)
  rw [he, ← hz]
  exact hw.symm

def originalSixthFibreZEquation : OriginalSixthFibrePolynomialOpen c ρ :=
  algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ) (MvPolynomial.X true) -
    originalSixthFibreBaseRead c ρ (originalSixthFibreFixedZ c i hi ρ)

private theorem sub_killed_of_same_image {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) {x y : A} (h : f x = f y) : f (x - y) = 0 :=
  (map_sub f x y).trans (sub_eq_zero.mpr h)

theorem originalSixthFibreZEquation_killed :
    originalSixthFibrePolynomialToFibre c i hi ρ (originalSixthFibreZEquation c i hi ρ) = 0 := by
  exact sub_killed_of_same_image (originalSixthFibrePolynomialToFibre c i hi ρ)
    ((originalSixthFibrePolynomial_Z_scalar c i hi ρ).trans
      (originalSixthFibrePolynomialToFibre_reads_base c i hi ρ (originalSixthFibreFixedZ c i hi ρ)).symm)

def originalSixthFibreZQuotient :
    (OriginalSixthFibrePolynomialOpen c ρ ⧸ Ideal.span ({originalSixthFibreZEquation c i hi ρ} :
      Set (OriginalSixthFibrePolynomialOpen c ρ))) →+* ActualOriginalSixthFibreRing c i hi ρ :=
  Ideal.Quotient.lift _ (originalSixthFibrePolynomialToFibre c i hi ρ) (by
    intro x hx
    have h : Ideal.span ({originalSixthFibreZEquation c i hi ρ} :
      Set (OriginalSixthFibrePolynomialOpen c ρ)) ≤ RingHom.ker (originalSixthFibrePolynomialToFibre c i hi ρ) :=
      by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact originalSixthFibreZEquation_killed c i hi ρ
    exact RingHom.mem_ker.mp (h hx))

theorem originalSixthFibreZQuotient_surjective :
    Function.Surjective (originalSixthFibreZQuotient c i hi ρ) := by
  intro x
  obtain ⟨a,ha⟩ := originalSixthFibrePolynomialToFibre_surjective c i hi ρ x
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  simpa only [originalSixthFibreZQuotient, Ideal.Quotient.lift_mk] using ha

#print axioms originalSixthFibreZEquation_killed
#print axioms originalSixthFibreZQuotient_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
