import D5GeoActualCartanDeformationWeylOrbit

/-! Literal equality of the five parameters is precisely equality
of points in the already specified Weyl orbit quotient. This uses
no invariant-ring description or analytic assertion about it. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

universe u v
variable {K : Type u} [Field K]

theorem actualD5_familyF_coefficient_reads (b : Vec K) :
    (familyF b).coeff 4 = -actualD5DeformationCoordinates b 0 ∧
    (familyF b).coeff 3 = actualD5DeformationCoordinates b 1 ∧
    (familyF b).coeff 2 = -actualD5DeformationCoordinates b 2 ∧
    (familyF b).coeff 1 = actualD5DeformationCoordinates b 3 := by
  have hzero (n : ℕ) (hn : n ≠ 0) :
      (Polynomial.C (actualD5DeformationCoordinates b 4) ^ 2).coeff n = 0 := by
    have hh := map_pow (Polynomial.C : K →+* Polynomial K)
      (actualD5DeformationCoordinates b 4) 2
    rw [← hh, Polynomial.coeff_C, if_neg hn]
  rw [actualD5_familyF_deformationCoordinates]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    exact hzero _ (by decide)

theorem actualD5DeformationCoordinates_eq_of_familyF_product {b c : Vec K}
    (hF : familyF b = familyF c) (hP : orbitProduct b = orbitProduct c) :
    actualD5DeformationCoordinates b = actualD5DeformationCoordinates c := by
  have h (n : ℕ) := congrArg (fun f : Polynomial K => f.coeff n) hF
  have hb := actualD5_familyF_coefficient_reads b
  have hc := actualD5_familyF_coefficient_reads c
  funext i
  fin_cases i
  · exact neg_injective (hb.1.symm.trans ((h 4).trans hc.1))
  · exact hb.2.1.symm.trans ((h 3).trans hc.2.1)
  · exact neg_injective (hb.2.2.1.symm.trans ((h 2).trans hc.2.2.1))
  · exact hb.2.2.2.symm.trans ((h 1).trans hc.2.2.2)
  · exact hP

namespace QuotientMap
theorem actualD5DeformationCoordinates_eq_iff_proj {B : Type v} (Q : QuotientMap K B)
    {b c : Vec K} :
    actualD5DeformationCoordinates b = actualD5DeformationCoordinates c ↔ Q.proj b = Q.proj c := by
  refine ⟨Q.actualD5DeformationCoordinates_eq_proj, ?_⟩
  intro h
  obtain ⟨w, hw, hbc⟩ := (Q.fibres b c).mp h
  apply actualD5DeformationCoordinates_eq_of_familyF_product
  · rw [← hbc, actualCartanFamilyF_weyl hw]
  · rw [← hbc, hw.product]
#print axioms actualD5DeformationCoordinates_eq_iff_proj
end QuotientMap

#print axioms actualD5_familyF_coefficient_reads
#print axioms actualD5DeformationCoordinates_eq_of_familyF_product
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
