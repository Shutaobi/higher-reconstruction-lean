import HROriginalKMD5GenericSingularPointLocalization
import Mathlib.RingTheory.Localization.Ideal

/-! At the genuine generic singular prime, localizing the actual
completed target equals quotienting the localized actual ambient
by the image of its actual equation. Both marked scalar legs are
literal. No completion or unbounded denominators have entered yet. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular HROriginalKMTargetSingularAxis
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

local instance originalD5GenericLocalizedAmbientPrime (d : K) :
    (RingHom.ker (originalD5AmbientAxisRead d)).IsPrime :=
  RingHom.ker_isPrime (originalD5AmbientAxisRead d)

local instance originalD5GenericLocalizedTargetPrime (d : K) :
    (RingHom.ker (actualD5TargetAxisRead d)).IsPrime :=
  RingHom.ker_isPrime (actualD5TargetAxisRead d)

theorem originalD5Generic_primeCompl_map :
    (RingHom.ker (originalD5AmbientAxisRead c)).primeCompl.map (actualD5TargetQuotient c) =
      (RingHom.ker (actualD5TargetAxisRead c)).primeCompl := by
  ext u
  constructor
  · rintro ⟨f, hf, rfl⟩
    change actualD5TargetAxisRead c (actualD5TargetQuotient c f) ≠ 0
    rw [actualD5TargetAxisRead_mk]
    exact hf
  · intro hu
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨f, ?_, rfl⟩
    change singSection c f ≠ 0
    rw [← actualD5TargetAxisRead_mk c f]
    exact hu

def originalD5LocalizedEquationIdeal : Ideal (OriginalD5AmbientGenericLocal c) :=
  Ideal.map (algebraMap (S K) (OriginalD5AmbientGenericLocal c)) (Local.equation c)

abbrev OriginalD5GenericAmbientQuotient :=
  OriginalD5AmbientGenericLocal c ⧸ originalD5LocalizedEquationIdeal c

def originalD5GenericAmbientQuotientFromTarget :
    Local.BaseRing c →+* OriginalD5GenericAmbientQuotient c :=
  Ideal.Quotient.lift (Local.equation c)
    ((Ideal.Quotient.mk (originalD5LocalizedEquationIdeal c)).comp
      (algebraMap (S K) (OriginalD5AmbientGenericLocal c))) (by
      intro f hf
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))

def originalD5GenericQuotientAlgebra :
    Algebra (Local.BaseRing c) (OriginalD5GenericAmbientQuotient c) :=
  (originalD5GenericAmbientQuotientFromTarget c).toAlgebra

private theorem originalD5GenericAmbientQuotient_isLocalization :
    letI := originalD5GenericQuotientAlgebra c
    IsLocalization (RingHom.ker (actualD5TargetAxisRead c)).primeCompl
      (OriginalD5GenericAmbientQuotient c) := by
  letI := originalD5GenericQuotientAlgebra c
  let f := actualD5TargetQuotient c
  let g := Ideal.Quotient.mk (originalD5LocalizedEquationIdeal c)
  have hq : g.comp (algebraMap (S K) (OriginalD5AmbientGenericLocal c)) =
      (algebraMap (Local.BaseRing c) (OriginalD5GenericAmbientQuotient c)).comp f := by
    apply RingHom.ext
    intro x
    rfl
  have hk : RingHom.ker g ≤
      Ideal.map (algebraMap (S K) (OriginalD5AmbientGenericLocal c)) (RingHom.ker f) := by
    change RingHom.ker (Ideal.Quotient.mk (originalD5LocalizedEquationIdeal c)) ≤
      Ideal.map (algebraMap (S K) (OriginalD5AmbientGenericLocal c))
        (RingHom.ker (Ideal.Quotient.mk (Local.equation c)))
    simp only [Ideal.mk_ker]
    exact le_rfl
  have h := IsLocalization.of_surjective
    (M := (RingHom.ker (originalD5AmbientAxisRead c)).primeCompl)
    (S := OriginalD5AmbientGenericLocal c)
    f Ideal.Quotient.mk_surjective g Ideal.Quotient.mk_surjective hq hk
  exact (originalD5Generic_primeCompl_map c) ▸ h

def actualD5GenericTargetLocalizationEquiv :
    letI := originalD5GenericQuotientAlgebra c
    OriginalD5GenericAmbientQuotient c ≃ₐ[Local.BaseRing c] OriginalD5TargetGenericLocal c := by
  letI := originalD5GenericQuotientAlgebra c
  letI := originalD5GenericAmbientQuotient_isLocalization c
  exact IsLocalization.algEquiv (RingHom.ker (actualD5TargetAxisRead c)).primeCompl
    (OriginalD5GenericAmbientQuotient c) (OriginalD5TargetGenericLocal c)

theorem actualD5GenericTargetLocalizationEquiv_read (f : S K) :
    actualD5GenericTargetLocalizationEquiv c
      (Ideal.Quotient.mk (originalD5LocalizedEquationIdeal c)
        (algebraMap (S K) (OriginalD5AmbientGenericLocal c) f)) =
      algebraMap (Local.BaseRing c) (OriginalD5TargetGenericLocal c) (actualD5TargetQuotient c f) := by
  letI := originalD5GenericQuotientAlgebra c
  exact (actualD5GenericTargetLocalizationEquiv c).commutes (actualD5TargetQuotient c f)

#print axioms originalD5Generic_primeCompl_map
#print axioms actualD5GenericTargetLocalizationEquiv
#print axioms actualD5GenericTargetLocalizationEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
