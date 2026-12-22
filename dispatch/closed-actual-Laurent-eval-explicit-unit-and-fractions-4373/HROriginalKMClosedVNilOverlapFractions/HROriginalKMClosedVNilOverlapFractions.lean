import HROriginalKMClosedVNilAxisMultiply
import HROriginalKMClosedNilLaurentEvaluation

/-! Every section of the principal nil ideal on a true adjacent
principal intersection has a Laurent coefficient: write a fraction
in the *original* overlap, perform the axis cut only after
multiplying by the verified nil generator, and keep its inverse mark. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] {A B : Type u} [CommRing A] [CommRing B]

theorem closedVNilOverlapCoefficient (j : Bool) (w : ClosedVPivotPoly K →+* A)
    (hw : Function.Surjective w) (f : A →+* B) (d : A)
    (E : Localization.Away d ≃+* B) (hE : ∀ a, E (algebraMap A (Localization.Away d) a) = f a)
    (n : B) (hp : n * f (w (MvPolynomial.X j)) = 0)
    (T : ClosedVReferenceTorus K →+* B) (m : Polynomial K →+* ClosedVReferenceTorus K)
    (hm : ∀ P, T (m P) = f (w (closedVAxisRestore K j P)))
    (u₀ : ClosedVReferenceTorus K) (hu : f d * T u₀ = 1) (z : B) :
    ∃ L : ClosedVReferenceTorus K, n*z = n*T L := by
  obtain ⟨N,a,ha⟩ := IsLocalization.Away.surj (S := Localization.Away d) d (E.symm z)
  have hz : z * (f d)^N = f a := by
    have h := congrArg E ha
    change E (E.symm z * (algebraMap A (Localization.Away d) d)^N) =
      E (algebraMap A (Localization.Away d) a) at h
    simpa only [E.map_mul, E.map_pow, E.apply_symm_apply, hE] using h
  obtain ⟨P,hP⟩ := hw a
  let Q := closedVAxisRead K j 0 P
  have hc : n * f a = n * T (m Q) := by
    rw [← hP, hm]
    exact closedVAxisMultiply K j (f.comp w) n hp P
  refine ⟨m Q * u₀^N, ?_⟩
  have hpow : (f d)^N * (T u₀)^N = 1 := by rw [← mul_pow, hu, one_pow]
  calc
    _ = (n*z * (f d)^N) * (T u₀)^N := by rw [mul_assoc (n*z), hpow, mul_one]
    _ = (n * f a) * (T u₀)^N := by rw [mul_assoc n, hz]
    _ = _ := by rw [hc, T.map_mul, T.map_pow, mul_assoc]

#print axioms closedVNilOverlapCoefficient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
