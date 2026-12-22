import D5ActualOriginalOldSixthFieldLocalization
import D5ActualOriginalOldWireAffineField

/-! The old Pu·H polynomial field open maps to the same actual
pre-arc sixth Wire field tensor. Its scalar and old polynomial
legs are the original two legs, not from an arc fixture. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface HROriginalOldWireFieldFibre
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (rho : HROriginalWireBase.Surface K →+* F)

abbrev OriginalOldSixthWireField := OriginalOldWireAffineField (originalSixthSurfaceScalar K) rho

local instance oldSixthPuHPolynomialRing_commRing : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))

local instance oldSixthFieldOpen_commRing : CommRing (OriginalOldSixthFieldOpen rho) :=
  inferInstanceAs (CommRing (Localization.Away (originalOldSixthFieldDen rho)))

def originalOldSixthField_viaOldOpen : OldSixthPuHPolynomialRing K →+* OriginalOldSixthWireField rho :=
  (originalOldWireAffineField_source (originalSixthSurfaceScalar K) rho).comp
    (oldSixthPuHPolynomialEquiv K).symm.toRingHom

theorem originalOldSixthField_Cartan_agree :
    CommRingCat.ofHom (originalOldSixthFieldCartan rho) ≫
      CommRingCat.ofHom (originalOldWireAffineField_scalar (originalSixthSurfaceScalar K) rho) =
    CommRingCat.ofHom (oldSixthPuHBaseScalar K) ≫
      CommRingCat.ofHom (originalOldSixthField_viaOldOpen rho) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  let e := oldSixthPuHPolynomialEquiv K
  let q := originalSixthSurfaceScalar K
  let z := originalBToSurface K b
  have h : e (q z) = oldSixthPuHBaseScalar K b :=
    DFunLike.congr_fun (oldSixthPuHPolynomialEquiv_exact_Cartan K) b
  have hu : e.symm (oldSixthPuHBaseScalar K b) = q z :=
    (congrArg e.symm h).symm.trans (e.symm_apply_apply (q z))
  change originalOldWireAffineField_scalar q rho (rho z) =
    originalOldWireAffineField_source q rho (e.symm (oldSixthPuHBaseScalar K b))
  rw [hu]
  exact (originalOldWireAffineField_reads_wire q rho z).symm

def originalOldSixthFieldOpenToWireFibre :
    OriginalOldSixthFieldOpen rho →+* OriginalOldSixthWireField rho :=
  ((originalOldSixthFieldOpen_isPushout rho).desc
    (CommRingCat.ofHom (originalOldWireAffineField_scalar (originalSixthSurfaceScalar K) rho))
    (CommRingCat.ofHom (originalOldSixthField_viaOldOpen rho))
    (originalOldSixthField_Cartan_agree rho)).hom

theorem originalOldSixthFieldOpenToWireFibre_reads_base (a : F) :
    originalOldSixthFieldOpenToWireFibre rho (originalOldSixthFieldOpen_scalar rho a) =
      originalOldWireAffineField_scalar (originalSixthSurfaceScalar K) rho a :=
  congrArg (fun h : CommRingCat.of F ⟶ CommRingCat.of (OriginalOldSixthWireField rho) => h.hom a)
    ((originalOldSixthFieldOpen_isPushout rho).inl_desc _ _ (originalOldSixthField_Cartan_agree rho))

theorem originalOldSixthFieldOpenToWireFibre_reads_old (a : OldSixthPuHPolynomialRing K) :
    originalOldSixthFieldOpenToWireFibre rho (originalOldSixthFieldOpen_read rho a) =
      originalOldSixthField_viaOldOpen rho a :=
  congrArg (fun h : CommRingCat.of (OldSixthPuHPolynomialRing K) ⟶
    CommRingCat.of (OriginalOldSixthWireField rho) => h.hom a)
    ((originalOldSixthFieldOpen_isPushout rho).inr_desc _ _ (originalOldSixthField_Cartan_agree rho))

#print axioms originalOldSixthField_Cartan_agree
#print axioms originalOldSixthFieldOpenToWireFibre_reads_base
#print axioms originalOldSixthFieldOpenToWireFibre_reads_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
end
