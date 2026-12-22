import D5ActualOriginalOldRawFrameDenseDomain
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The own 32 independent old Raw affine opens, in the precise
integral-cover form used by actual structure-sheaf separation. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open W4Universal HROriginalKMRawAllExactPullbacks HROriginalKMMonoFamilyAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance oldFrameGammaCoverAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance oldFrameGammaCoverRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

local instance oldFrameGammaCoverInclOpen (a : OriginalPublishedFrameIndex) :
    IsOpenImmersion (independentOldRawChartIncl K a) :=
  (independentOldRawAtlas K).gluedIncl_open ⟨a⟩

def actualOriginalOldAffineGammaChart (a : OriginalPublishedFrameIndex) : CommRingCat.{u} :=
  CommRingCat.of (OriginalRawFrameClosureRing K a.1 a.2)

def actualOriginalOldAffineGammaOpen (a : OriginalPublishedFrameIndex) : (independentOldRawScheme K).Opens :=
  (independentOldRawChartIncl K a).opensRange

def actualOriginalOldAffineGammaOpenIso (a : OriginalPublishedFrameIndex) :
    Spec (actualOriginalOldAffineGammaChart K a) ≅ (actualOriginalOldAffineGammaOpen K a : Scheme) :=
  (independentOldRawChartIncl K a).isoOpensRange

theorem actualOriginalOldAffineGammaChart_domain (a : OriginalPublishedFrameIndex) :
    IsDomain (actualOriginalOldAffineGammaChart K a) :=
  originalOldRawFrameRing_isDomain K a

theorem actualOriginalOldAffineGammaOpenIso_reads (a : OriginalPublishedFrameIndex) :
    (actualOriginalOldAffineGammaOpenIso K a).hom ≫ (actualOriginalOldAffineGammaOpen K a).ι =
      independentOldRawChartIncl K a :=
  Scheme.Hom.isoOpensRange_hom_ι _

theorem actualOriginalOldAffineGammaOpen_iSup :
    (⨆ a : OriginalPublishedFrameIndex, actualOriginalOldAffineGammaOpen K a) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, y, hy⟩ := (independentOldRawAtlas K).glueData.ι_jointly_surjective x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a.down, y, hy⟩

#print axioms actualOriginalOldAffineGammaOpenIso_reads
#print axioms actualOriginalOldAffineGammaChart_domain
#print axioms actualOriginalOldAffineGammaOpen_iSup
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
