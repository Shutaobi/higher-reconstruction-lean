import D5GeoKMUniversalSixthActualVInjection

/-! The sixth universal graph uses one original projective affine
frame on all of D(P_u): U_j/V_j for j≤3, and V₄/U₄ in the last
projective factor. The other projective frame is used on the old
W₄ pivot, so those ratios are reciprocals on the common open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

def universalSixthTailIndices (j : Fin 4) : Finset (Fin 5) :=
  Finset.univ.filter (fun k => j.castSucc < k)

def universalSixthTail (j : Fin 4) : OldUBase K :=
  ∏ k ∈ universalSixthTailIndices j, oldULambda K k

omit [CharZero K] in
private theorem universalSixth_tail_dvd (j : Fin 4) :
    universalSixthTail K j ∣ oldUPu K := by
  refine ⟨∏ k ∈ (universalSixthTailIndices j)ᶜ, oldULambda K k, ?_⟩
  exact (Finset.prod_mul_prod_compl (universalSixthTailIndices j) (oldULambda K)).symm

def universalSixthGraphNumerator (j : Fin 4) : OldUBase K :=
  if j.val = 3 then oldUV K * oldULambda K 4 else oldUV K ^ (2 - j.val) * oldUH K

def universalSixthGraphDenominator (j : Fin 4) : OldUBase K :=
  if j.val = 3 then oldUH K else universalSixthTail K j

theorem universalSixthGraphDenominator_isUnit (j : Fin 4) :
    IsUnit (oldUBaseToPu K (universalSixthGraphDenominator K j)) := by
  by_cases h : j.val = 3
  · rw [universalSixthGraphDenominator, if_pos h]
    exact actual_oldU_H_unit_on_universal_Pu K
  · rw [universalSixthGraphDenominator, if_neg h]
    exact IsLocalization.Away.isUnit_of_dvd (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
      (map_dvd (oldUCoeff K) (universalSixth_tail_dvd K j))

def universalSixthGraphRatio (j : Fin 4) : OldUPrincipal K :=
  oldUBaseToPu K (universalSixthGraphNumerator K j) *
    ↑((universalSixthGraphDenominator_isUnit K j).unit⁻¹)

theorem universalSixthGraphRatio_mul_denominator (j : Fin 4) :
    universalSixthGraphRatio K j * oldUBaseToPu K (universalSixthGraphDenominator K j) =
      oldUBaseToPu K (universalSixthGraphNumerator K j) := by
  rw [universalSixthGraphRatio, mul_assoc,
    Units.inv_mul_of_eq (universalSixthGraphDenominator_isUnit K j).unit_spec, mul_one]

#print axioms universalSixthGraphDenominator_isUnit
#print axioms universalSixthGraphRatio_mul_denominator

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
