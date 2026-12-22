import HROriginalKMOriginalArcSixthPolynomial
import D5ActualOriginalChartFibreRing

/-! Specialize the actual sixth arc Pu·H polynomial open along the
literal scalar disk→Surface→R_c→F, keeping its free V,Ẑ labels.
The resulting localization is not assumed nonempty at an arbitrary
field point. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcScalarSquare HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMMarkedAffineProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c : K) (ρ : Local.BaseRing c →+* F)

def originalSixthFibreDiskScalar : Base K →+* F :=
  ρ.comp ((morphism c).comp (affineArcFromDisk c))

def originalSixthFibrePolynomialSpecialize : OriginalSixthArcPolynomial K →+* MvPolynomial Bool F :=
  MvPolynomial.map (originalSixthFibreDiskScalar c ρ)

def originalSixthFibrePuH : MvPolynomial Bool F :=
  originalSixthFibrePolynomialSpecialize c ρ (originalSixthArcPuH K c)

abbrev OriginalSixthFibrePolynomialOpen := Localization.Away (originalSixthFibrePuH c ρ)

local instance arcOpenRingLocal : CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))
local instance fibreArcOpenRingLocal : CommRing (OriginalSixthFibrePolynomialOpen c ρ) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthFibrePuH c ρ)))

def originalSixthFibreBaseRead : F →+* OriginalSixthFibrePolynomialOpen c ρ :=
  (algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ)).comp MvPolynomial.C
def originalSixthFibreArcPolyRead : OriginalSixthArcPolynomialOpen K c →+* OriginalSixthFibrePolynomialOpen c ρ :=
  localizeAlong (originalSixthFibrePolynomialSpecialize c ρ) (originalSixthArcPuH K c)

theorem originalSixthFibrePolynomial_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixthFibreDiskScalar c ρ))
      (CommRingCat.ofHom (originalSixthArcDiskRead K c))
      (CommRingCat.ofHom (originalSixthFibreBaseRead c ρ))
      (CommRingCat.ofHom (originalSixthFibreArcPolyRead c ρ)) := by
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : Base K →+* OriginalSixthArcPolynomial K))
      (CommRingCat.ofHom (originalSixthFibreDiskScalar c ρ))
      (CommRingCat.ofHom (originalSixthFibrePolynomialSpecialize c ρ))
      (CommRingCat.ofHom (MvPolynomial.C : F →+* MvPolynomial Bool F)) :=
    freePolynomial_baseChange_isPushout Bool (originalSixthFibreDiskScalar c ρ)
  have Q : IsPushout (principalBase (originalSixthArcPuH K c))
      (CommRingCat.ofHom (originalSixthFibrePolynomialSpecialize c ρ))
      (CommRingCat.ofHom (originalSixthFibreArcPolyRead c ρ))
      (principalTarget (originalSixthFibrePolynomialSpecialize c ρ) (originalSixthArcPuH K c)) :=
    principalLocalization_isPushout (originalSixthFibrePolynomialSpecialize c ρ) (originalSixthArcPuH K c)
  have h := (P.paste_horiz Q).flip
  simpa only [principalBase, principalTarget, originalSixthArcDiskRead, originalSixthFibreBaseRead,
    ← CommRingCat.ofHom_comp] using h

#print axioms originalSixthFibrePolynomial_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
