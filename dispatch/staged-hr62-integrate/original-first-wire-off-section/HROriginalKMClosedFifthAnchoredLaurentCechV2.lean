import HROriginalKMClosedNilLaurentPolynomialCech

/-! Elementary Čech calculation for the pulled cover of the fifth
marked projective line. There is one left affine, two copies of
the same right affine, and three copies of its common torus.
The only used cocycle equations are on triples with the left
chart as last vertex. Identifying those restrictions with the
actual closed-fibre pair/triple maps is a separate step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K]

structure ClosedFifthAnchoredLaurentCechOne where
  vv : ∀ r t : Fin 5, r<t → ClosedVReferenceTorus K
  toLeft : Fin 5 → ClosedVReferenceTorus K
  rightPair : Polynomial K
  rightPair_reads : vv 2 3 (by decide) = closedVReferenceNegative K rightPair
  anchor : ∀ r t (h : r<t), vv r t h + toLeft t = toLeft r

/-- A two-chart right inverse, with plus and reciprocal polynomial reads
on the same marked Laurent ring. -/
theorem closedVReferenceCechDifference_surjective (x : ClosedVReferenceTorus K) :
    ∃ L R : Polynomial K,
      closedVReferenceRead K L - closedVReferenceNegative K R = x := by
  obtain ⟨A,B,h⟩ := closedLaurentPolynomial_split K x
  refine ⟨A,-(Polynomial.X*B),?_⟩
  rw [map_neg, map_mul, closedVReferenceNegative_X, sub_neg_eq_add, ←h]

theorem closedFifthAnchoredLaurentCech_exact (C : ClosedFifthAnchoredLaurentCechOne K) :
    ∃ (L R₂ R₃ : Polynomial K) (T : Fin 5 → ClosedVReferenceTorus K),
      T 2 = closedVReferenceNegative K R₂ ∧
      T 3 = closedVReferenceNegative K R₃ ∧
      R₃-R₂ = C.rightPair ∧
      (∀ r t (ht : r<t), T t-T r = C.vv r t ht) ∧
      ∀ r, closedVReferenceRead K L - T r = C.toLeft r := by
  obtain ⟨L,R,h⟩ := closedVReferenceCechDifference_surjective K (C.toLeft 2)
  let T : Fin 5 → ClosedVReferenceTorus K := fun r => closedVReferenceRead K L - C.toLeft r
  have ht (r t : Fin 5) (hr : r<t) : T t-T r = C.vv r t hr := by
    change (closedVReferenceRead K L-C.toLeft t)-(closedVReferenceRead K L-C.toLeft r) = _
    calc
      _ = C.toLeft r-C.toLeft t := by abel
      _ = _ := (eq_sub_of_add_eq (C.anchor r t hr)).symm
  have h₂ : T 2 = closedVReferenceNegative K R := by
    change closedVReferenceRead K L-C.toLeft 2 = _
    rw [←h]
    abel
  have h₃ : T 3 = closedVReferenceNegative K (R+C.rightPair) := by
    have ht' := sub_eq_iff_eq_add.mp (ht 2 3 (by decide))
    rw [C.rightPair_reads, h₂] at ht'
    rw [map_add]
    exact ht'.trans (add_comm _ _)
  refine ⟨L,R,R+C.rightPair,T,h₂,h₃,by abel,ht,?_⟩
  intro r
  change closedVReferenceRead K L-(closedVReferenceRead K L-C.toLeft r)=_
  abel

#print axioms closedVReferenceCechDifference_surjective
#print axioms closedFifthAnchoredLaurentCech_exact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
