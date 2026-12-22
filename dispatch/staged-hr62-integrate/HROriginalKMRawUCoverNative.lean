import HROriginalKMRawUCoverNativeOpens
import D5GeoKMUniversalOriginalWholeURawPrimeCover
import Mathlib.AlgebraicGeometry.Gluing

/-! On the *whole* original raw u-frame, the two actual opens D(V)
and D(Pu) jointly cover. Neither base localization is imposed on the
ambient raw closure before proving this. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUCoverNative

open HROriginalKMRawUCoverNativeOpens
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

def actualRawUCoverChart : Bool → Scheme.{u}
  | false => actualRawUVChart K f
  | true => actualRawUPuChart K f

def actualRawUCoverIncl : (b : Bool) → actualRawUCoverChart K f b ⟶ originalRawFrameClosureSpec K false f
  | false => actualRawUVIncl K f
  | true => actualRawUPuIncl K f

theorem actualRawUCoverIncl_open (b : Bool) : IsOpenImmersion (actualRawUCoverIncl K f b) := by
  cases b
  · exact actualRawUVIncl_open K f
  · exact actualRawUPuIncl_open K f

theorem actualRawUCover_jointly (x : originalRawFrameClosureSpec K false f) :
    ∃ (b : Bool) (y : actualRawUCoverChart K f b), (actualRawUCoverIncl K f b).base y = x := by
  have h := originalWholeRawU_V_Pu_primeCover K f (RingHom.id (OriginalRawFrameClosureRing K false f)) x
  change x ∈ PrimeSpectrum.basicOpen (actualRawUVmark K f) ∨
    x ∈ PrimeSpectrum.basicOpen (originalWholeRawUSixthPuMark K f) at h
  rcases h with hV | hPu
  · rw [← actualRawUVIncl_range K f] at hV
    obtain ⟨y, hy⟩ := hV
    exact ⟨false, y, hy⟩
  · rw [← actualRawUPuIncl_range K f] at hPu
    obtain ⟨y, hy⟩ := hPu
    exact ⟨true, y, hy⟩

def actualRawUCover : Scheme.OpenCover.{0} (originalRawFrameClosureSpec K false f) :=
  Scheme.Cover.mkOfCovers Bool (actualRawUCoverChart K f) (actualRawUCoverIncl K f)
    (actualRawUCover_jointly K f) (actualRawUCoverIncl_open K f)

#print axioms actualRawUCover_jointly
#print axioms actualRawUCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUCoverNative
