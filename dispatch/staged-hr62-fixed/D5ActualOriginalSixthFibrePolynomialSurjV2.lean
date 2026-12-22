import D5ActualSixthFibrePolynomialBaseChange
import D5ActualOriginalChartFibreRing

/-! The freely specialized and then localized sixth affine chart
surjects onto the actual field tensor with the additional relations
fixing the original contraction target. Its two legs are exact. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalChartFieldFibre
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

abbrev ActualOriginalSixthFibreRing := originalChartFieldFibreRing c (originalSixthSurfaceScalar K) i hi ρ

def originalSixthFibreViaArcPolynomial :
    OriginalSixthArcPolynomialOpen K c →+* ActualOriginalSixthFibreRing c i hi ρ :=
  (originalChartFieldFibre_arc c (originalSixthSurfaceScalar K) i hi ρ).comp
    (originalArcSixthPolynomialEquiv K c).symm.toRingHom

local instance actualSixthFibreArcOpenCommRing : CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))

private def originalSixthFibreToFieldTensor_baseCat : CommRingCat.of F ⟶
    CommRingCat.of (ActualOriginalSixthFibreRing c i hi ρ) :=
  CommRingCat.ofHom (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi ρ)

private def originalSixthFibreToFieldTensor_arcCat : CommRingCat.of (OriginalSixthArcPolynomialOpen K c) ⟶
    CommRingCat.of (ActualOriginalSixthFibreRing c i hi ρ) :=
  CommRingCat.ofHom (originalSixthFibreViaArcPolynomial c i hi ρ)

theorem originalSixthFibreArcDisk_agree :
    (CommRingCat.ofHom (originalSixthFibreDiskScalar c ρ) : CommRingCat.of (Base K) ⟶ CommRingCat.of F) ≫
      originalSixthFibreToFieldTensor_baseCat c i hi ρ =
    (CommRingCat.ofHom (originalSixthArcDiskRead K c) :
      CommRingCat.of (Base K) ⟶ CommRingCat.of (OriginalSixthArcPolynomialOpen K c)) ≫
      originalSixthFibreToFieldTensor_arcCat c i hi ρ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  let q := originalSixthSurfaceScalar K
  let f := originalChartFieldFibre_scalar c q i hi ρ
  let g := originalChartFieldFibre_arc c q i hi ρ
  let e := originalArcSixthPolynomialEquiv K c
  let z := affineArcFromDisk c t
  have hw : f (ρ (morphism c z)) = g (affineTargetToFirstArc c q i hi z) :=
    congrArg (fun h : CommRingCat.of (Surface c) ⟶ CommRingCat.of (ActualOriginalSixthFibreRing c i hi ρ) =>
      h.hom z) (originalChartFieldFibre_isPushout c q i hi ρ).w
  have ha : affineTargetToFirstArc c q i hi z = diskToFirstArcTensor c q t :=
    DFunLike.congr_fun (affineTargetToFirstArc_reads_disk c q i hi) t
  have hb : e.symm (originalSixthArcDiskRead K c t) = diskToFirstArcTensor c q t :=
    (congrArg e.symm (originalArcSixthPolynomialEquiv_disk K c t)).symm.trans
      (e.symm_apply_apply (diskToFirstArcTensor c q t))
  change f (ρ (morphism c z)) = g (e.symm (originalSixthArcDiskRead K c t))
  rw [hb]
  exact hw.trans (congrArg g ha)

def originalSixthFibrePolynomialToFibre :
    OriginalSixthFibrePolynomialOpen c ρ →+* ActualOriginalSixthFibreRing c i hi ρ :=
  ((originalSixthFibrePolynomial_isPushout c ρ).desc
    (originalSixthFibreToFieldTensor_baseCat c i hi ρ)
    (originalSixthFibreToFieldTensor_arcCat c i hi ρ)
    (originalSixthFibreArcDisk_agree c i hi ρ)).hom

theorem originalSixthFibrePolynomialToFibre_reads_base (a : F) :
    originalSixthFibrePolynomialToFibre c i hi ρ (originalSixthFibreBaseRead c ρ a) =
      originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi ρ a :=
  congrArg (fun h : CommRingCat.of F ⟶ CommRingCat.of (ActualOriginalSixthFibreRing c i hi ρ) => h.hom a)
    ((originalSixthFibrePolynomial_isPushout c ρ).inl_desc _ _ (originalSixthFibreArcDisk_agree c i hi ρ))

theorem originalSixthFibrePolynomialToFibre_reads_arc (a : OriginalSixthArcPolynomialOpen K c) :
    originalSixthFibrePolynomialToFibre c i hi ρ (originalSixthFibreArcPolyRead c ρ a) =
      originalSixthFibreViaArcPolynomial c i hi ρ a :=
  congrArg (fun h : CommRingCat.of (OriginalSixthArcPolynomialOpen K c) ⟶
      CommRingCat.of (ActualOriginalSixthFibreRing c i hi ρ) => h.hom a)
    ((originalSixthFibrePolynomial_isPushout c ρ).inr_desc _ _ (originalSixthFibreArcDisk_agree c i hi ρ))

theorem originalSixthFibrePolynomialToFibre_surjective :
    Function.Surjective (originalSixthFibrePolynomialToFibre c i hi ρ) := by
  let q := originalSixthSurfaceScalar K
  let A := firstArcTensor c q
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) A := chartAffineContractionAlgebra c q i hi
  let f := originalSixthFibrePolynomialToFibre c i hi ρ
  let e := originalArcSixthPolynomialEquiv K c
  change Function.Surjective (f : OriginalSixthFibrePolynomialOpen c ρ → F ⊗[Surface c] A)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero f⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,(map_add f a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | tmul k a =>
    let x := originalSixthFibreBaseRead c ρ k
    let y := originalSixthFibreArcPolyRead c ρ (e a)
    refine ⟨x * y, ?_⟩
    have hx : f x = originalChartFieldFibre_scalar c q i hi ρ k :=
      originalSixthFibrePolynomialToFibre_reads_base c i hi ρ k
    have hy : f y = originalChartFieldFibre_arc c q i hi ρ a :=
      (originalSixthFibrePolynomialToFibre_reads_arc c i hi ρ (e a)).trans
        (congrArg (originalChartFieldFibre_arc c q i hi ρ) (e.symm_apply_apply a))
    rw [map_mul, hx, hy]
    change (k ⊗ₜ[Surface c] (1 : A)) * ((1 : F) ⊗ₜ[Surface c] a) = k ⊗ₜ[Surface c] a
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

#print axioms originalSixthFibreArcDisk_agree
#print axioms originalSixthFibrePolynomialToFibre_reads_base
#print axioms originalSixthFibrePolynomialToFibre_reads_arc
#print axioms originalSixthFibrePolynomialToFibre_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
